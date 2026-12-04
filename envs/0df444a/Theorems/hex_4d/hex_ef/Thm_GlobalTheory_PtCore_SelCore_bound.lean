-- Prove2me | Theorems.hex_4d.hex_ef.Thm_GlobalTheory_PtCore_SelCore_bound
-- name    : GlobalTheory.PtCore.SelCore.bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:08:38.044745+00:00
-- url     : https://prove2.me/theorems/4def370f-a96e-5641-b7c9-3b577f75ede2
-- title:
--   Sel Core: bound
-- statement:
--   The Sel Core construction uses the bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsRhoPtOfSplitting.lean#L115-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsRhoPtOfSplitting.lean#L115-L126

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_0a.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockComplementLattice
import Definitions.hex_76.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TwistedTriples
import Definitions.hex_15.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsJumpMultiset
import Definitions.hex_bd.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceCoefficientRing
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Theorems.hex_97.hex_48.Thm_UnitOfRootAlt_Bridge_CrisLoc_unitOfRootSeries_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.PtCore
variable (D : D7)

theorem GlobalTheory.PtCore.SelCore.bound {D : D7} {C : NChoice D}
    {ρ : ∀ i : D.nd.Loc, D.nd.X i → (Formalism.MainNotions.N.GE D.nd →* GL (Fin D.R.r) (D.nd.O i))} (h : SelCore D C ρ)
    (i : D.nd.Loc) (b : ℝ) (hb : 0 ≤ b)
    (hs : ∀ s : D.ntw.Sig (C.twI (D.nd.w i)), BlochKatoReduction.Gen.goodS (BlochKatoReduction.bk0 D) (C.twI (D.nd.w i)) s →
      D.ntw.jS _ s = D.nd.j i → D.ntw.side _ s = C.sd (D.nd.w i) →
      BlochKatoReduction.Gen.sLen (BlochKatoReduction.bk0 D) (C.twI (D.nd.w i)) s (C.k' (D.nd.w i)) (C.Q (D.nd.w i)) (psiG D C (D.nd.w i)) ≤
        ENNReal.ofReal b) :
    ∀ π ∈ D.nd.Zgood i, Br.sFin D.loc D.nbr i (ρ i) π ∧ (Br.sPi D.loc D.nbr i (ρ i) π : ℝ) ≤ b := by sorry
