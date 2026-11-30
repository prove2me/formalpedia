-- Prove2me | Theorems.hex_c4.hex_52.Thm_Formalism_L2_SG_Pf_AllRowsRedKerA_mem_span_of_all
-- name    : Formalism.L2.SG.Pf.AllRowsRedKerA.mem_span_of_all
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:43:10.021127+00:00
-- url     : https://prove2.me/theorems/c452a005-1a2e-4f4d-9d26-4d039f276cb0
-- title:
--   All Rows Red Ker A: mem span of all
-- statement:
--   The All Rows Red Ker A construction uses the mem span of all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsRedKerA.lean#L409-L445
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsRedKerA.lean#L409-L445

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

theorem Formalism.L2.SG.Pf.AllRowsRedKerA.mem_span_of_all {E : Type} [Field E] [NumberField E] {p : ℕ} (hp : p.Prime)
    (hun : ∀ P : Ideal (𝓞 E), P.IsMaximal → (p : 𝓞 E) ∈ P → (p : 𝓞 E) ∉ P ^ 2) {a : 𝓞 E}
    (ha : ∀ P : Ideal (𝓞 E), P.IsMaximal → (p : 𝓞 E) ∈ P → a ∈ P) : a ∈ Ideal.span {((p : ℕ) : 𝓞 E)} := by sorry
