-- Prove2me | Theorems.hex_6f.hex_d4.Thm_Formalism_L2_Host_HChar_ValuesIn_qb
-- name    : Formalism.L2.Host.HChar.ValuesIn.qb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T05:28:20.474255+00:00
-- url     : https://prove2.me/theorems/6fd407ff-3876-5a33-a540-0e7db49bfc56
-- title:
--   Values In: qb
-- statement:
--   The Values In construction uses the qb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharGal.lean#L173-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharGal.lean#L173-L176

import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_bc.hex_e0.Def_Formalism_LocalToGlobal_UnitaryNorms_CharGal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.ConjugateSelfDual ReciprocityTheory.Gal

theorem Formalism.L2.Host.HChar.ValuesIn.qb {D : D7} (T : HostTied D) {χ : HChar D.host.E} {s : ℝ} (h : χ.ValuesIn s D.what₂.embLL)
    (v : HeightOneSpectrum (𝓞 D.host.E)) (hv : χ.UnrAt v) : ∃ y : D.what₂.LL, T.fr.ι (T.jLL y) = χ.valTw s v := by sorry
