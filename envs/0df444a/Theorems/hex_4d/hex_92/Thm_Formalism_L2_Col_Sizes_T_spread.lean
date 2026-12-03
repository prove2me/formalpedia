-- Prove2me | Theorems.hex_4d.hex_92.Thm_Formalism_L2_Col_Sizes_T_spread
-- name    : Formalism.L2.Col.Sizes.T_spread
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T05:22:30.030248+00:00
-- url     : https://prove2.me/theorems/4d92d7e9-afc8-5f1c-84c8-52d985cb288a
-- title:
--   Sizes: T spread
-- statement:
--   The Sizes construction uses the T spread property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AbelianHostFieldConditions.lean#L522-L528
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AbelianHostFieldConditions.lean#L522-L528

import Mathlib
import Definitions.hex_d3.hex_78.Def_Formalism_LocalRingCardinality_Params
import Definitions.hex_29.hex_9d.Def_Formalism_LocalRingCardinality_DataCoeff
import Definitions.hex_96.hex_4b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_FmZeroHLatEmpty
import Definitions.hex_d2.hex_38.Def_Formalism_LocalToGlobal_UnitaryNorms_RealCyclotomicTwoPower
import Definitions.hex_5e.hex_24.Def_Formalism_LocalToGlobal_UnitaryNorms_AdjoinCycZeta
import Definitions.hex_fa.hex_ad.Def_Formalism_LocalToGlobal_Divisibility_ConjugationAtDistinguishedPlace
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV Formalism.FrobeniusOrbits
attribute [instance] Fields.fieldF Fields.nfF Fields.fieldE Fields.nfE Fields.fieldK Fields.nfK Fields.algFE
  Fields.starE Fields.starK Fields.ftTau Fields.deTau
attribute [instance] Primes.ftWord Primes.deWord
open Formalism.L2.Col.Sizes
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {a : ℝ}

theorem Formalism.L2.Col.Sizes.T_spread (h : Sizes Pr W a) (u : Pr.Word) (j : ℕ) (hj : j ≤ R.m) (τ : X.Tau) :
    (W.lamN u j τ).spread < (Pr.T u : ℤ) := by sorry
