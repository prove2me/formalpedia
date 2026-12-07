-- Prove2me | Theorems.hex_83.hex_f2.Thm_GlobalTheory_CompanionTheory_Published_latticeCurve_eq_weierstrassCurve
-- name    : GlobalTheory.CompanionTheory.Published.latticeCurve_eq_weierstrassCurve
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:22:52.219692+00:00
-- url     : https://prove2.me/theorems/83f20652-2eb7-59fa-b650-2693eec0255a
-- title:
--   Published: lattice Curve eq weierstrass Curve
-- statement:
--   The Published construction uses the lattice Curve eq weierstrass Curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ComplexMultiplicationJacquetShalika.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ComplexMultiplicationJacquetShalika.lean#L14-L16

import Mathlib
import Definitions.hex_ec.hex_d2.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_ComplexMultiplicationJPremises
import Definitions.hex_df.hex_0d.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassField
import Definitions.hex_eb.hex_97.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ComplexMultiplicationJacquetShalika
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

theorem GlobalTheory.CompanionTheory.Published.latticeCurve_eq_weierstrassCurve (L : PeriodPair) :
    GlobalTheory.latticeCurve L = weierstrassCurve L := by sorry
