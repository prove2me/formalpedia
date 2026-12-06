-- Prove2me | Theorems.hex_8a.hex_97.Thm_GlobalTheory_CompanionTheory_OmGlue_res_key
-- name    : GlobalTheory.CompanionTheory.OmGlue.res_key
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:32:22.644055+00:00
-- url     : https://prove2.me/theorems/8a9747ac-bf64-5b5b-a74f-392ace9c90c0
-- title:
--   Om Glue: res key
-- statement:
--   The Om Glue construction uses the res key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AffineSmoothFormsBijective.lean#L146-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AffineSmoothFormsBijective.lean#L146-L160

import Mathlib
import Definitions.hex_28.hex_3e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_AffineHodgeIsomorphisms_IsFormT
import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_6d.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_TopRes
import Definitions.hex_a0.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_ZarAbs
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_54.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GrCechFin
import Definitions.hex_f5.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CovGlue
import Definitions.hex_aa.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupH0NormalCoboundary
import Definitions.hex_2d.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmMapEqMOm
import Definitions.hex_1f.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctorId
import Definitions.hex_02.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OntoFormLaws
import Definitions.hex_be.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepresentativeRestrict
import Definitions.hex_49.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineSmoothFormsBijective
import Theorems.hex_94.hex_41.Thm_GlobalTheory_CompanionTheory_GrCech_inU_mono
import Theorems.hex_fc.hex_e0.Thm_GlobalTheory_CompanionTheory_GrVB_inU_mono
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OmGlue
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT
variable {K : Type} [CommRing K] {Z : Scheme.{0}}

theorem GlobalTheory.CompanionTheory.OmGlue.res_key (hN : OmNat) (K : Type) [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (a : ℕ)
    {V V' : X.Opens} (k : V' ≤ V) :
    ∃ φ : Sec q V →ₐ[K] Sec q V', (∀ g, φ g = (X.presheaf.map (homOfLE k).op).hom g) ∧
      ∀ e e', IsOm q V a e → IsOm q V' a e' → ∀ ω,
        (resU (G q a) (inU_mono q k)).pull a (e ω) = e' (omMap φ a ω) := by sorry
