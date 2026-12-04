-- Prove2me | Theorems.hex_c2.hex_59.Thm_GlobalTheory_SuppTop_intAt_nat
-- name    : GlobalTheory.SuppTop.intAt_nat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:35:58.136491+00:00
-- url     : https://prove2.me/theorems/c259c1de-fe63-509b-a9c3-3edb25dfe7d1
-- title:
--   Supp Top: int At nat
-- statement:
--   The Supp Top construction uses the int At nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DatumSupportDivLatticeFinal.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DatumSupportDivLatticeFinal.lean#L12-L13

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_cd.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
open GlobalTheory GlobalTheory.SuppTop
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.SuppTop.intAt_nat (P : HeightOneSpectrum (𝓞 E)) (c : ℕ) : IntAt P (c : E) := by sorry
