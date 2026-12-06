-- Prove2me | Theorems.hex_a0.hex_cb.Thm_GlobalTheory_LatDetDeg_locP_eq_of_locBasis
-- name    : GlobalTheory.LatDetDeg.locP_eq_of_locBasis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:55:11.861493+00:00
-- url     : https://prove2.me/theorems/a0cbd003-6453-5488-a944-1e81bcb08558
-- title:
--   Lat Det Deg: loc P eq of loc Basis
-- statement:
--   The Lat Det Deg construction uses the loc P eq of loc Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeDeterminantLineTwoHermitianLattices.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeDeterminantLineTwoHermitianLattices.lean#L16-L25

import Mathlib
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_c0.hex_d2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LcvBasis
import Definitions.hex_3c.hex_e5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxRules
import Definitions.hex_79.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeDeterminantLineTwoHermitianLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatDetDeg
open NumberField IsDedekindDomain Module Formalism.BasicNotions GlobalTheory.FlatLine
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem GlobalTheory.LatDetDeg.locP_eq_of_locBasis {𝔓 : HeightOneSpectrum (𝓞 K)} {L : Submodule (𝓞 K) (Fin n → K)} {m : ℕ}
    {b : Fin m → Fin n → K} (hb : GlobalTheory.PtDeg.LocBasis 𝔓 L b) :
    Formalism.HermitianLatticesTheory.localization₂ 𝔓.asIdeal L = Formalism.HermitianLatticesTheory.localization₂ 𝔓.asIdeal (Submodule.span (𝓞 K) (Set.range b)) := by sorry
