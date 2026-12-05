-- Prove2me | Theorems.hex_d3.hex_5a.Thm_GlobalTheory_CompanionTheory_GE_KerSupp_isProper_image
-- name    : GlobalTheory.CompanionTheory.GE.KerSupp.isProper_image
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T21:01:24.342824+00:00
-- url     : https://prove2.me/theorems/d35a1e4e-a111-5914-a5ba-60e5b942375d
-- title:
--   Ker Supp: is Proper image
-- statement:
--   The Ker Supp construction uses the is Proper image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PushforwardClosedSystemAuxiliary.lean#L33-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PushforwardClosedSystemAuxiliary.lean#L33-L43

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_ec.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PushforwardClosedSystemAuxiliary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.KerSupp

theorem GlobalTheory.CompanionTheory.GE.KerSupp.isProper_image {S Y X : Scheme.{0}} (f : Y ⟶ X) (p : X ⟶ S) [IsSeparated p]
    [LocallyOfFiniteType p] [QuasiCompact p] [IsProper f] (hY : IsProper (f ≫ p)) :
    IsProper (f.ker.subschemeι ≫ p) := by sorry
