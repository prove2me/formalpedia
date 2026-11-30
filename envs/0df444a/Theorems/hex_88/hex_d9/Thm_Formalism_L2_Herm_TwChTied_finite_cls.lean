-- Prove2me | Theorems.hex_88.hex_d9.Thm_Formalism_L2_Herm_TwChTied_finite_cls
-- name    : Formalism.L2.Herm.TwChTied.finite_cls
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:44:38.297736+00:00
-- url     : https://prove2.me/theorems/88d9321a-f09d-57a6-bc82-464ad7284a0f
-- title:
--   Tw Ch Tied: finite cls
-- statement:
--   The Tw Ch Tied construction uses the finite cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianColumns/TiedQC.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianColumns/TiedQC.lean#L63-L66

import Definitions.hex_ad.hex_93.Def_Formalism_LocalToGlobal_HermitianColumns_StepLevelQ
import Definitions.hex_68.hex_46.Def_Formalism_LocalToGlobal_HermitianColumns_CoordinateLatticeSelfDual
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_e0.hex_26.Def_Formalism_LocalToGlobal_HermitianColumns_TiedQC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Herm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [instance] TwChTied.ChFin TwChTied.YbFin TwChTied.YbAct

theorem Formalism.L2.Herm.TwChTied.finite_cls {D : D7} {inQ : D.what₂.Tup → HeightOneSpectrum (𝓞 D.host.F) → Prop} (T : TwChTied D inQ)
    (u : D.what₂.Word) (μ : D.what₂.Tup) (hμ : μ ≠ D.what₂.mu0) (i : ℕ) (h1 : 1 ≤ i) (hm : i ≤ D.R.m) (β : T.Ch u μ i) :
    Finite (ClassSet (UFin D.sp.cm (D.sp.X i)) ((T.lev u μ i h1 hm β).U.subgroupOf (UAf D.sp.cm (D.sp.X i)))) := by sorry
