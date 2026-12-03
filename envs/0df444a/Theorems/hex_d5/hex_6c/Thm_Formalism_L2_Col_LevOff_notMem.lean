-- Prove2me | Theorems.hex_d5.hex_6c.Thm_Formalism_L2_Col_LevOff_notMem
-- name    : Formalism.L2.Col.LevOff.notMem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T07:00:05.419554+00:00
-- url     : https://prove2.me/theorems/d56c01ba-ec25-57fc-88a0-e2bd9240f759
-- title:
--   Lev Off: not Mem
-- statement:
--   The Lev Off construction uses the not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L1324-L1328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L1324-L1328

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

theorem Formalism.L2.Col.LevOff.notMem {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {S0 : Set (HeightOneSpectrum (𝓞 E))}
    (P : LevOff ST SG S0) : (P.1 ∉ ST ∧ conjPrime₂ P.1 ∉ ST) ∧ (P.1 ∉ SG ∧ conjPrime₂ P.1 ∉ SG) ∧ (P.1 ∉ S0 ∧ conjPrime₂ P.1 ∉ S0) := by sorry
