-- Prove2me | Theorems.hex_b5.hex_cb.Thm_GlobalTheory_Growth_compare
-- name    : GlobalTheory.Growth.compare
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:53:45.654299+00:00
-- url     : https://prove2.me/theorems/b5cb3e39-349e-52c8-8790-f2d063b60c37
-- title:
--   Growth: compare
-- statement:
--   The Growth construction uses the compare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ChebotarevInductionGrowBoundOfPresentation.lean#L315-L451
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ChebotarevInductionGrowBoundOfPresentation.lean#L315-L451

import Mathlib
import Definitions.hex_f2.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepresentsOfComputes
import Definitions.hex_71.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetMemSpanAdjugate
import Definitions.hex_2e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOneOfMemProKer
import Definitions.hex_fc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CokEquivOfExact
import Definitions.hex_8f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffMemOfPowMul
import Definitions.hex_99.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffMemOfToLamMem
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevInductionGrowBoundOfPresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
  GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet
open GlobalTheory GlobalTheory.Growth
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} {bkP : BKPh X}
  {i : X.Tw}
variable {s : X.Sig i} {M R n : ℕ} {d : PlE D.host → (GE N →* Multiplicative (ZMod (X.l i ^ M)))}
  {A : Finset (PlE D.host)} {L : Subgroup (GE N)} {z : GE N} {P : Fin R ⊕ Fin n → PlE D.host}
  {P' : Fin R ⊕ Fin (n + 1) → PlE D.host}

theorem GlobalTheory.Growth.compare (hT : TameQuotient) (hn : n < R) (hM : nu X i + 1 ≤ M) (hL : Small2 i s M L z) (hS : PiLocalization₂ i M d A L z P')
    (hE : Ext P P') {Q Q' : Finset (PlE D.host)} (hQ : IsQ P Q) (hQ' : IsQ P' Q') {a a' : ℕ}
    {Φ : Matrix (Fin a) (Fin a) (abelian₂ X i M (Fin R ⊕ Fin n))} {Φ' : Matrix (Fin a') (Fin a') (abelian₂ X i M (Fin R ⊕ Fin (n + 1)))}
    (hΦ : Computes bkP i s M (fun q => d (P q)) Q Φ) (hΦ' : Computes bkP i s M (fun q => d (P' q)) Q' Φ') :
    ∃ u : MvPolynomial (Fin R ⊕ Fin n) (X.O0 i), u.coeff 0 = 0 ∧ IsUnit (u.coeff (Finsupp.single (.inl ⟨n, hn⟩) 1)) ∧
      toRed X i M _ (toLam X i M _ u ^ (2 * D.R.r) * Φ.det) ∈
        Ideal.span {toRed X i M _ (restr X i M (Sum.map id Fin.castSucc) Φ'.det)} ∧
      (a' = 0 ∨ ∀ b c, toRed X i M _ (toLam X i M _ u ^ (2 * D.R.r) * Φ.adjugate b c) ∈
        Ideal.span (Set.range fun p : Fin a' × Fin a' =>
          toRed X i M _ (restr X i M (Sum.map id Fin.castSucc) (Φ'.adjugate p.2 p.1)))) := by sorry
