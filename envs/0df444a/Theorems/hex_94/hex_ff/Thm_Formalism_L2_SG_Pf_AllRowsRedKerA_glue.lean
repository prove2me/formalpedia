-- Prove2me | Theorems.hex_94.hex_ff.Thm_Formalism_L2_SG_Pf_AllRowsRedKerA_glue
-- name    : Formalism.L2.SG.Pf.AllRowsRedKerA.glue
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:33:13.300122+00:00
-- url     : https://prove2.me/theorems/94ff22db-3695-5ec8-aff5-9ffe0b0b6641
-- title:
--   All Rows Red Ker A: glue
-- statement:
--   The All Rows Red Ker A construction uses the glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsRedKerA.lean#L447-L489
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsRedKerA.lean#L447-L489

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

theorem Formalism.L2.SG.Pf.AllRowsRedKerA.glue {p : ℕ} (hp : p.Prime)
    (hun : ∀ P : Ideal (𝓞 I.E), P.IsMaximal → (p : 𝓞 I.E) ∈ P → (p : 𝓞 I.E) ∉ P ^ 2) {x : I.Gf}
    (hx : x ∈ I.Kset)
    (h : ∀ w : HeightOneSpectrum (𝓞 I.E), (p : 𝓞 I.E) ∈ w.asIdeal → ∀ y ∈ I.Lf, (I.fmat x - 1) *ᵥ y ∈ Lq I w) :
    x ∈ I.Kg p := by sorry
