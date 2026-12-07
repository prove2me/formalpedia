-- Prove2me | Theorems.hex_c1.hex_ba.Thm_GlobalTheory_CompanionTheory_LeviGen_prY_mul_prY
-- name    : GlobalTheory.CompanionTheory.LeviGen.prY_mul_prY
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:19:39.710619+00:00
-- url     : https://prove2.me/theorems/c1baf08c-1134-5e05-8150-c556189a6aa7
-- title:
--   Levi Gen: pr Y mul pr Y
-- statement:
--   The Levi Gen construction uses the pr Y mul pr Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitOfComm.lean#L69-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitOfComm.lean#L69-L72

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open Formalism.UG (cT)
noncomputable section
open Matrix
open Formalism.UG (cT)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviGen
variable {A : Type} [CommRing A] {s : A →+* A} {n r : ℕ} {J : Matrix (Fin n) (Fin n) A}
  {X Y : Matrix (Fin n) (Fin r) A}
variable (hxx : cT s X * J * X = 0) (hyy : cT s Y * J * Y = 0) (hxy : cT s X * J * Y = 1)
  (hyx : cT s Y * J * X = 1)
include hxy

theorem GlobalTheory.CompanionTheory.LeviGen.prY_mul_prY (d e : Fin r → A) : prY s J X Y d * prY s J X Y e = prY s J X Y (d * e) := by sorry
