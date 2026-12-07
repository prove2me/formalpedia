-- Prove2me | Theorems.hex_bf.hex_ab.Thm_GlobalTheory_CompanionTheory_Published_latticeCurve_j
-- name    : GlobalTheory.CompanionTheory.Published.latticeCurve_j
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:23:27.400486+00:00
-- url     : https://prove2.me/theorems/bfab3e0d-bd55-5450-9d0d-5ffd9d759316
-- title:
--   Published: lattice Curve j
-- statement:
--   The Published construction uses the lattice Curve j property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ComplexMultiplicationJacquetShalika.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ComplexMultiplicationJacquetShalika.lean#L23-L24

import Mathlib
import Definitions.hex_ec.hex_d2.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_ComplexMultiplicationJPremises
import Definitions.hex_df.hex_0d.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassField
import Definitions.hex_eb.hex_97.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ComplexMultiplicationJacquetShalika
import Theorems.hex_1b.hex_d6.Thm_GlobalTheory_latticeCurve_j

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField GroundTheory.Global GroundTheory.Global.Elliptic
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Published
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

theorem GlobalTheory.CompanionTheory.Published.latticeCurve_j (L : PeriodPair) : (GlobalTheory.latticeCurve L).j = (weierstrassCurve L).j := by sorry
