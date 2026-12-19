-- Prove2me | Theorems.hex_a0.hex_6d.Thm_UpperTheory_V_Sd_EG_mem_iff_eq
-- name    : UpperTheory.V.Sd.EG.mem_iff_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T14:36:05.416673+00:00
-- url     : https://prove2.me/theorems/a06da7e4-6152-5bec-8193-e59eb0318a16
-- title:
--   EG: mem iff eq
-- statement:
--   The EG construction uses the mem iff eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/ClosedHeckeCosets/HeckeIdealEnd.lean#L160-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/ClosedHeckeCosets/HeckeIdealEnd.lean#L160-L161

import Definitions.hex_04.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_HolRep
import Definitions.hex_1d.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_SpanUnif
import Definitions.hex_6c.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ClosedHeckeCosets_HeckeIdealEnd
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual Polynomial UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Sd UpperTheory.V.Sd.EG

theorem UpperTheory.V.Sd.EG.mem_iff_eq (v : Pl ℚ) {l : ℕ} (hl : l.Prime) : (l : 𝓞 ℚ) ∈ v.asIdeal ↔ normV v = l := by sorry
