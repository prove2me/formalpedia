-- Prove2me | Theorems.hex_b9.hex_b4.Thm_Formalism_IndefR_Seed_FrmC_frMat_unimod
-- name    : Formalism.IndefR.Seed.FrmC.frMat_unimod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:25:38.448962+00:00
-- url     : https://prove2.me/theorems/b9b49b89-32ce-5198-b481-b4b979a7cea8
-- title:
--   Frm C: fr Mat unimod
-- statement:
--   The Frm C construction uses the fr Mat unimod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L621-L628
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L621-L628

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mi
open IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.FrmC
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E]
variable (O : Subring E) (n k a c : ℕ) (l1 l2 : E) (sc : ℕ → E) (pz : E)
include n

theorem Formalism.IndefR.Seed.FrmC.frMat_unimod (PP : HeightOneSpectrum (𝓞 E)) (hn : n = a + c) (hka : k ≤ a) (h12 : l1 + l2 = 1)
    (hsc0 : ∀ i, sc i ≠ 0) (hpz0 : pz ≠ 0) (hl1 : IntAt PP l1) (hl2 : IntAt PP l2) (hpz : IntAt PP pz)
    (hpzU : IntAt PP pz⁻¹) (hsc : ∀ i, IntAt PP (sc i)) (hscU : ∀ i, IntAt PP (sc i)⁻¹) :
    UnimodAt PP (frMat n k a c l1 l2 sc pz) := by sorry
