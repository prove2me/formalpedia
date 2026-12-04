-- Prove2me | Theorems.hex_7b.hex_de.Thm_P2M_Formalism_L2_Col_HeckeEx_conjPrime_under__6f20c0b662ed
-- name    : P2M_Formalism_L2_Col_HeckeEx_conjPrime_under__6f20c0b662ed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:43:02.301863+00:00
-- url     : https://prove2.me/theorems/7bde1cff-bdb1-5f29-98b0-6d7b060d3aa6
-- title:
--   P2 M Formalism L2 Col Hecke Ex conj Prime under  6f20c0b662ed: P2 M Formalism L2 Col Hecke Ex conj Prime under  6f20c0b662ed
-- statement:
--   The P2 M Formalism L2 Col Hecke Ex conj Prime under  6f20c0b662ed construction uses the P2 M Formalism L2 Col Hecke Ex conj Prime under  6f20c0b662ed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeEx.lean#L142-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeEx.lean#L142-L151

import Mathlib
import Definitions.hex_e4.hex_53.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExCol
import Definitions.hex_32.hex_00.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExFacts
import Definitions.hex_ee.hex_f8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteEtaGenerators_CompEqEmbedding
import Definitions.hex_d6.hex_1d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfinityTypeCharacter_ContinuousUnitsMap
import Definitions.hex_bd.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GlobalFormGenerator_IntValuationConjP
import Definitions.hex_fd.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HostFieldFacts_HostFieldFacts
import Definitions.hex_f1.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HostPrimeSplitting_FinrankOE
import Definitions.hex_e5.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HostPrimeSplitting_DSplit
import Definitions.hex_2e.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTypeEmbeddings_OnePsi
import Definitions.hex_d4.hex_5d.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExMu
import Definitions.hex_be.hex_c8.Def_Formalism_LocalToGlobal_Columns_HeckeEx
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
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Col.HeckeEx
open Formalism.L2.Host Formalism.L2.Host.CharEx
variable {X : Fields}
variable {Pr : Primes X} {m : ℕ} (Ch : Chars X Pr m) (σ₀ : X.K →+* ℂ) (j : Fin m)
variable (hT : TameLocEx)
variable {Ch σ₀ j hT}

theorem P2M_Formalism_L2_Col_HeckeEx_conjPrime_under__6f20c0b662ed (hX : X.Ok) (w : HeightOneSpectrum (𝓞 X.E)) : (cP X w).under (𝓞 X.F) = w.under (𝓞 X.F) := by sorry

alias «Formalism».«L2».«Col».«HeckeEx».«conjPrime_under₂» := P2M_Formalism_L2_Col_HeckeEx_conjPrime_under__6f20c0b662ed
