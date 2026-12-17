-- Prove2me | Theorems.hex_aa.hex_6c.Thm_GlobalTheory_GenFibClosure_isAlgebraic_of_injective
-- name    : GlobalTheory.GenFibClosure.isAlgebraic_of_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:59:36.263672+00:00
-- url     : https://prove2.me/theorems/aa6cba62-bcd6-5563-840c-26f56f9490b5
-- title:
--   Gen Fib Closure: is Algebraic of injective
-- statement:
--   The Gen Fib Closure construction uses the is Algebraic of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteGenericFibreClosureInterResidueCharFibre.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteGenericFibreClosureInterResidueCharFibre.lean#L22-L26

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_80.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingKrullDimQuotientLeOfMinimalPrimes
import Definitions.hex_06.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGenericFibreClosureInterResidueCharFibre
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_01.hex_92.Thm_GlobalTheory_ZM_SiegelUniversal_isAlgebraic_of_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSAmp
open scoped TensorProduct
open GlobalTheory GlobalTheory.GenFibClosure

theorem GlobalTheory.GenFibClosure.isAlgebraic_of_injective {B S : Type} [CommRing B] [CommRing S] [Algebra ℚ S] [Module.Finite ℚ S]
    (f : B →+* S) (hf : Function.Injective f) : Algebra.IsAlgebraic ℤ B := by sorry
