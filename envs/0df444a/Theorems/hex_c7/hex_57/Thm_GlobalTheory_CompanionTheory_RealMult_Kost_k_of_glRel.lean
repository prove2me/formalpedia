-- Prove2me | Theorems.hex_c7.hex_57.Thm_GlobalTheory_CompanionTheory_RealMult_Kost_k_of_glRel
-- name    : GlobalTheory.CompanionTheory.RealMult.Kost.k_of_glRel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:42:11.797834+00:00
-- url     : https://prove2.me/theorems/c7573eac-4831-5ca8-b2ce-3d8d172d8f95
-- title:
--   Kost: k of gl Rel
-- statement:
--   The Kost construction uses the k of gl Rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPermOfMapEq.lean#L361-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPermOfMapEq.lean#L361-L362

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_20.hex_1f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKTypeMultiplicityOneUnconditional
import Definitions.hex_98.hex_2b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_WtProj
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_53.hex_32.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactCasimirHighestWeight
import Definitions.hex_20.hex_d0.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantCompactSpan
import Definitions.hex_9c.hex_b4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsPowEqZero
import Definitions.hex_3e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GelfandInvariantsDetermineMultiset
import Definitions.hex_f7.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPermOfMapEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealMult GlobalTheory.CompanionTheory.RealMult.Kost
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open CompanionTheory.D.LK (Pos Cn Sup Wt bd lift allT Ft InN ev evK evd Ref wt cpt om)
open CompanionTheory.D.DSIC (KRel KUnit KStab)
open Formalism.REAL (GlRel KHighest IsWeight etr)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.RealMult.Kost.k_of_glRel {E : Fin n → Fin n → Module.End ℂ V} (h : GlRel E) : KRel (allT n) E := by sorry
