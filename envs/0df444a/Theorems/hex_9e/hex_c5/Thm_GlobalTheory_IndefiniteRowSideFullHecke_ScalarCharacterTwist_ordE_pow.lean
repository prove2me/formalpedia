-- Prove2me | Theorems.hex_9e.hex_c5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ScalarCharacterTwist_ordE_pow
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ScalarCharacterTwist.ordE_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:09:59.757212+00:00
-- url     : https://prove2.me/theorems/9ec5e1dd-9f65-52f7-af04-2d610aa7cbc2
-- title:
--   Scalar Character Twist: ord E pow
-- statement:
--   The Scalar Character Twist construction uses the ord E pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/ScalarCharacterTwist.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/ScalarCharacterTwist.lean#L25-L28

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_16.hex_7e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ScalarCharacterTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ScalarCharacterTwist
open Formalism.BasicNotions Formalism.MainNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)

theorem GlobalTheory.IndefiniteRowSideFullHecke.ScalarCharacterTwist.ordE_pow (w : HeightOneSpectrum (𝓞 K)) (k : K) (n : ℕ) : ordE w (k ^ n) = n * ordE w k := by sorry
