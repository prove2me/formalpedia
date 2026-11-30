-- Prove2me | Theorems.hex_69.hex_57.Thm_Formalism_L2_Pj_kapA_Op
-- name    : Formalism.L2.Pj.kapA_Op
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:30:51.502455+00:00
-- url     : https://prove2.me/theorems/69575b47-2d39-5a1d-8b3e-0c3491d19def
-- title:
--   Pj: kap A Op
-- statement:
--   The Pj construction uses the kap A Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ValuedUnif.lean#L69-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ValuedUnif.lean#L69-L81

import Definitions.hex_e2.hex_12.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPt
import Definitions.hex_9c.hex_13.Def_Formalism_LocalToGlobal_ProjectiveLattices_ValuedUnif
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain WithZero
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j}
variable {E : PtExt X} {hM : IntAtExt X E} {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF}
  {la : HeightOneSpectrum (𝓞 B.KO)} (h : IsUnif (OsK (xplus X E hM) la G.w) (unifO (xplus X E hM) la G.N))
  (ζ : PtsG G la) [IsDVRAt ζ] (T : CDVR) (ι : Loc ζ →+* T.V) (hι : AddValPres ζ ι)

theorem Formalism.L2.Pj.kapA_Op (y : Op (xplus X E hM) la G.N) :
    kapA h ζ T ι hι (algebraMap (Op (xplus X E hM) la G.N) (Kp (xplus X E hM) la G.N) y) =
      algebraMap T.V T.Fr (ι (algebraMap (Op (xplus X E hM) la G.N) (Loc ζ) y)) := by sorry
