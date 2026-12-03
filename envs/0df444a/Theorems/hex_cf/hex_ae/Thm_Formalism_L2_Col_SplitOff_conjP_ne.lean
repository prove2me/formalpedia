-- Prove2me | Theorems.hex_cf.hex_ae.Thm_Formalism_L2_Col_SplitOff_conjP_ne
-- name    : Formalism.L2.Col.SplitOff.conjP_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T07:00:05.720199+00:00
-- url     : https://prove2.me/theorems/cfaeb670-3b71-5a0e-a92a-a52b04813d90
-- title:
--   Split Off: conj P ne
-- statement:
--   The Split Off construction uses the conj P ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L1317-L1318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L1317-L1318

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.Col.SplitOff.conjP_ne {S0 : Set (HeightOneSpectrum (𝓞 E))} (P : SplitOff S0) : conjPrime₂ P.1 ≠ P.1 := by sorry
