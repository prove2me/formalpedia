-- Prove2me | Theorems.hex_a9.hex_fe.Thm_Formalism_L2_SG_Pf_AllRowsRedKerA_hform_wLat0_right
-- name    : Formalism.L2.SG.Pf.AllRowsRedKerA.hform_wLat0_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:32:21.199632+00:00
-- url     : https://prove2.me/theorems/a9fe038c-820c-501f-81ea-04278dad8cd3
-- title:
--   All Rows Red Ker A: hform w Lat0 right
-- statement:
--   The All Rows Red Ker A construction uses the hform w Lat0 right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsRedKerA.lean#L233-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsRedKerA.lean#L233-L254

import Mathlib
import Definitions.hex_1c.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RedBasicsPf
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_af.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRedKerA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsRedKerA
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
variable (I : AutInst)

theorem Formalism.L2.SG.Pf.AllRowsRedKerA.hform_wLat0_right {w : HeightOneSpectrum (𝓞 I.E)} {l : Fin I.n → I.E} (hl : l ∈ wLat0 I w)
    {u : Fin I.n → I.E} (hu : u ∈ I.L) : ∃ c ∈ w.asIdeal, Formalism.UG.hform (starRingEnd I.E) I.J u l = (c : I.E) := by sorry
