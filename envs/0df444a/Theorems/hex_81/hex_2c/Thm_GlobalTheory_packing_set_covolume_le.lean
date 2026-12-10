-- Prove2me | Theorems.hex_81.hex_2c.Thm_GlobalTheory_packing_set_covolume_le
-- name    : GlobalTheory.packing_set_covolume_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T15:22:01.237055+00:00
-- url     : https://prove2.me/theorems/812c524b-933a-5d7d-b383-3e7b56030869
-- title:
--   Global Theory: packing set covolume le
-- statement:
--   The Global Theory construction uses the packing set covolume le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPackingSetMeasureGeCovolume.lean#L18-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPackingSetMeasureGeCovolume.lean#L18-L53

import Mathlib
import Definitions.hex_cd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PermMMulTranspose
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarIndependentOfOrthonormalFrame
import Definitions.hex_a5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalCongruenceConjMemArithmeticGroup
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_dc.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyCompactSecondCountableBorelCountable
import Definitions.hex_31.hex_9c.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_MuCardLeTwo
import Definitions.hex_df.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPackingSetMeasureGeCovolume
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.CovTop.VolUp
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.IndefR.Lev Formalism.IndefR.Datum GlobalTheory.AdelicScalar
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory
open MeasureTheory
open scoped Pointwise

theorem GlobalTheory.packing_set_covolume_le :
    ∀ (H : Type) [Group H] [MeasurableSpace H] [MeasurableMul H] (ν : Measure H) (Γ : Subgroup H), Countable Γ → ∃ F : Set H, MeasurableSet F ∧ covolume Γ H ν ≤ ν F ∧ ∀ γ ∈ Γ, ∀ y ∈ F, γ * y ∈ F → γ = 1 := by sorry
