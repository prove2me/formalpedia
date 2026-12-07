-- Prove2me | Theorems.hex_4c.hex_fd.Thm_GlobalTheory_CompanionTheory_HeckeCosets_ord_det_eq_zero
-- name    : GlobalTheory.CompanionTheory.HeckeCosets.ord_det_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:13:02.153344+00:00
-- url     : https://prove2.me/theorems/4cfd3a34-7cbd-5fdf-b50f-2788bec1ae76
-- title:
--   Hecke Cosets: ord det eq zero
-- statement:
--   The Hecke Cosets construction uses the ord det eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeCosetRepresentatives.lean#L216-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeCosetRepresentatives.lean#L216-L227

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1b.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetRepresentatives
import Theorems.hex_cb.hex_3f.Thm_GroundTheory_Automorphic_GodementSectionLocal_ord_det_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeCosets
open Ad3 Ad3.R
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.HeckeCosets.ord_det_eq_zero {y : GL (Fin 2) F} (hy : y ∈ integralGL F 2) :
    ord (y : Matrix (Fin 2) (Fin 2) F).det = 0 := by sorry
