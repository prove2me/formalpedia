-- Prove2me | Theorems.hex_52.hex_97.Thm_GlobalTheory_StepTwo_StartInd_computes_map
-- name    : GlobalTheory.StepTwo.StartInd.computes_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:45:19.302662+00:00
-- url     : https://prove2.me/theorems/5297fac9-d484-5f5c-92c3-9f7e54387da3
-- title:
--   Start Ind: computes map
-- statement:
--   The Start Ind construction uses the computes map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousCocycleChangeScalarsBack.lean#L195-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousCocycleChangeScalarsBack.lean#L195-L222

import Mathlib
import Definitions.hex_5c.hex_77.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Small2
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_cc.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaElementActsByScalar
import Definitions.hex_29.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOpenNormalSubgroupUnderInertia
import Definitions.hex_7a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCocycleChangeScalarsBack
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
  GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet GlobalTheory.TameQuot
open GlobalTheory GlobalTheory.StepTwo GlobalTheory.StepTwo.StartInd
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} (bkP : BKPh X) (i : X.Tw)

theorem GlobalTheory.StepTwo.StartInd.computes_map (s : X.Sig i) (M : ℕ) {ι ι' : Type} (d : ι → (GE N →* Multiplicative (ZMod (X.l i ^ M))))
    (d' : ι' → (GE N →* Multiplicative (ZMod (X.l i ^ M)))) (π : abelian₂ X i M ι →ₐ[X.O0 i] abelian₂ X i M ι')
    (hπ : Function.Surjective π) (hκ : ∀ g, π (delInv i M d g : (abelian₂ X i M ι)ˣ) = (delInv i M d' g : (abelian₂ X i M ι')ˣ))
    (Q Q' : Finset (PlE D.host))
    (hQ : ∀ (B : Type) [AddCommGroup B] [Module (abelian₂ X i M ι') B] [TopologicalSpace B] [DiscreteTopology B],
      (∀ b : B, ∃ n : ℕ, (X.l i ^ n) • b = 0) →
      selOn bkP i (Tgl i s) (delInv i M d') B Q' = selOn bkP i (Tgl i s) (delInv i M d') B Q)
    {a : ℕ} (Φ : Matrix (Fin a) (Fin a) (abelian₂ X i M ι)) (h : Computes bkP i s M d Q Φ) :
    Computes bkP i s M d' Q' (Φ.map π) := by sorry
