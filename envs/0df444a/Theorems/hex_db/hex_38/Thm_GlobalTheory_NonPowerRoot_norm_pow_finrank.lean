-- Prove2me | Theorems.hex_db.hex_38.Thm_GlobalTheory_NonPowerRoot_norm_pow_finrank
-- name    : GlobalTheory.NonPowerRoot.norm_pow_finrank
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:12:50.812878+00:00
-- url     : https://prove2.me/theorems/db38f423-1650-42eb-b581-5ce4980e9a39
-- title:
--   Non Power Root: norm pow finrank
-- statement:
--   The Non Power Root construction uses the norm pow finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralNormLe.lean#L12-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralNormLe.lean#L12-L24

import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_e5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralNormLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.NonPowerRoot

theorem GlobalTheory.NonPowerRoot.norm_pow_finrank {l : ℕ} [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l))
    [FiniteDimensional ℚ_[l] K] (x : K) :
    ‖(x : PadicAlgCl l)‖ ^ Module.finrank ℚ_[l] K = ‖Algebra.norm ℚ_[l] x‖ := by sorry
