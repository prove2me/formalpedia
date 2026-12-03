-- Prove2me | Theorems.hex_5e.hex_7a.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_deuring_heilbronn_lossy
-- name    : Formalism.HermitianLattices.Ext.PrimesInProgressions.deuring_heilbronn_lossy
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T05:28:20.685069+00:00
-- url     : https://prove2.me/theorems/5e7a1604-a091-5ae0-a382-916f94ee8fa3
-- title:
--   Primes In Progressions: deuring heilbronn lossy
-- statement:
--   The Primes In Progressions construction uses the deuring heilbronn lossy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/GenusMeanAsymptotics/JacobiCharacterSums/PNTDHB.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/GenusMeanAsymptotics/JacobiCharacterSums/PNTDHB.lean#L13-L15

import Definitions.hex_26.hex_3d.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTDHPos
import Definitions.hex_76.hex_e0.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTDHCauchy
import Definitions.hex_6f.hex_7d.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTDHLocal
import Definitions.hex_85.hex_37.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_TuranPowerSumBound
import Definitions.hex_fe.hex_89.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTDHDom
import Definitions.hex_42.hex_a9.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTDHIneqF
import Definitions.hex_59.hex_01.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTDHHyper
import Definitions.hex_76.hex_25.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTDHPrime
import Definitions.hex_c5.hex_b2.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_DeuringHeilbronnFinishTuran
import Definitions.hex_73.hex_f4.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTDHB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.PrimesInProgressions

theorem Formalism.HermitianLattices.Ext.PrimesInProgressions.deuring_heilbronn_lossy : DeuringHeilbronnMB := by sorry
