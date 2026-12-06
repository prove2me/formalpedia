-- Prove2me | Theorems.hex_86.hex_90.Thm_GlobalTheory_CompanionTheory_GE_PSupp_secs_eq_univ_of_disjoint_badSet
-- name    : GlobalTheory.CompanionTheory.GE.PSupp.secs_eq_univ_of_disjoint_badSet
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:46:28.192421+00:00
-- url     : https://prove2.me/theorems/86908b71-bab3-5ec9-be60-bbc79e3fad46
-- title:
--   PSupp: secs eq univ of disjoint bad Set
-- statement:
--   The PSupp construction uses the secs eq univ of disjoint bad Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionsEqUnivOffBadSupport.lean#L62-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionsEqUnivOffBadSupport.lean#L62-L67

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_61.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsetOfClosedFibre
import Definitions.hex_94.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesClosedSystem
import Definitions.hex_c5.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionsEqUnivOffBadSupport
import Theorems.hex_33.hex_98.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_univ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.PSupp
noncomputable section
variable {X : Scheme.{0}}

theorem GlobalTheory.CompanionTheory.GE.PSupp.secs_eq_univ_of_disjoint_badSet {X : Scheme.{0}} {P : X.Modules} (hP : P.IsQuasicoherent)
    (S : Subobject P) (hS : (S : X.Modules).IsQuasicoherent) (U : X.Opens) (hU : IsAffineOpen U)
    (hd : Disjoint (U : Set X) (badSet S)) : secs S U = Set.univ := by sorry
