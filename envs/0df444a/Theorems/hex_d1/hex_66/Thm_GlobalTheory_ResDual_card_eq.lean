-- Prove2me | Theorems.hex_d1.hex_66.Thm_GlobalTheory_ResDual_card_eq
-- name    : GlobalTheory.ResDual.card_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:35:58.591145+00:00
-- url     : https://prove2.me/theorems/d1669ce3-2046-5f67-aafe-40c0b06584eb
-- title:
--   Res Dual: card eq
-- statement:
--   The Res Dual construction uses the card eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidualSelmerFinrankEqDual.lean#L155-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidualSelmerFinrankEqDual.lean#L155-L249

import Mathlib
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_cc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFCocIff
import Definitions.hex_19.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalDualityFiniteDiscreteModulesStatement
import Definitions.hex_09.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemDualBlochKatoOfOrthogonalResidualStatement
import Definitions.hex_b7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualBlochKatoLatticeDualOrthogonalStatement
import Definitions.hex_d0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmerBaseChangeCoefficientFieldStatement
import Definitions.hex_2e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCountOfSetupStatement
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Definitions.hex_6a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmerFinrankEqDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.ResDual
open GlobalTheory GlobalTheory.ResDual
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
set_option maxHeartbeats 1600000

theorem GlobalTheory.ResDual.card_eq (hPT : PoitouTateTotallyComplex) (hLF : LocalFiniteness) (hLD : LocalTateDuality) (hLE : LocalEulerChar)
    (hGF : GlobalFiniteness) (hGE : GlobalEulerChar) (h4 : Gen.ArchimedeanSignatureMatching) (bkP : BKPh X) (i : X.Tw) (s : X.Sig i)
    (h : GalHyp bkP i s) [TopologicalSpace (IsLocalRing.ResidueField (X.O0 i))]
    [DiscreteTopology (IsLocalRing.ResidueField (X.O0 i))] (ρ : GE N →* GL (Fin D.R.r) (X.O0 i)) (hρ : IsDual i s ρ) :
    Finite (selOn bkP i (Tgl i s) (1 : GE N →* (IsLocalRing.ResidueField (X.O0 i))ˣ) (IsLocalRing.ResidueField (X.O0 i)) ∅) ∧
    Finite (selOn bkP i ρ (1 : GE N →* (IsLocalRing.ResidueField (X.O0 i))ˣ) (IsLocalRing.ResidueField (X.O0 i)) ∅) ∧
    Nat.card (selOn bkP i (Tgl i s) (1 : GE N →* (IsLocalRing.ResidueField (X.O0 i))ˣ)
      (IsLocalRing.ResidueField (X.O0 i)) ∅) =
    Nat.card (selOn bkP i ρ (1 : GE N →* (IsLocalRing.ResidueField (X.O0 i))ˣ) (IsLocalRing.ResidueField (X.O0 i)) ∅) := by sorry
