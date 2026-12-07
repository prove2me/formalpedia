-- Prove2me | Theorems.hex_ca.hex_9f.Thm_P2M_GlobalTheory_CompanionTheory_BoxBound_height_mul_le__cd9eadb5a502
-- name    : P2M_GlobalTheory_CompanionTheory_BoxBound_height_mul_le__cd9eadb5a502
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:03:41.793719+00:00
-- url     : https://prove2.me/theorems/ca9fcd7d-5434-59b2-8eb7-4c1120902ae4
-- title:
--   P2 M Global Theory Companion Theory Box Bound height mul le  cd9eadb5a502: P2 M Global Theory Companion Theory Box Bound height mul le  cd9eadb5a502
-- statement:
--   The P2 M Global Theory Companion Theory Box Bound height mul le  cd9eadb5a502 construction uses the P2 M Global Theory Companion Theory Box Bound height mul le  cd9eadb5a502 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsGrowthUniform.lean#L33-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsGrowthUniform.lean#L33-L54

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_af.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicGLHomeomorphInfiniteFinite
import Definitions.hex_ad.hex_08.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaInfinite
import Definitions.hex_0f.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGrowthUniform
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open scoped NumberField.AdeleRing
open IsDedekindDomain Matrix Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BoxBound
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_BoxBound_height_mul_le__cd9eadb5a502 (y z : GL (Fin a) (Cinf E)) :
    CuspRep.height (y * z) ≤ (1 + 2 * a) * (CuspRep.height y * CuspRep.height z) := by sorry

alias «GlobalTheory».«CompanionTheory».«BoxBound».«height_mul_le'» := P2M_GlobalTheory_CompanionTheory_BoxBound_height_mul_le__cd9eadb5a502
