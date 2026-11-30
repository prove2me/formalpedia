-- Prove2me | Theorems.hex_57.hex_a6.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_Pf_LvGam____a3b7d50449d9
-- name    : P2M_Formalism_MainNotions_N_Ln03_Pf_Pf_LvGam____a3b7d50449d9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:06:10.517943+00:00
-- url     : https://prove2.me/theorems/57a63d19-b79d-53f4-bfb8-42d75c151197
-- title:
--   P2 M Formalism Main Notions N Ln03 Pf Pf Lv Gam    a3b7d50449d9: P2 M Formalism Main Notions N Ln03 Pf Pf Lv Gam    a3b7d50449d9
-- statement:
--   The P2 M Formalism Main Notions N Ln03 Pf Pf Lv Gam    a3b7d50449d9 construction uses the P2 M Formalism Main Notions N Ln03 Pf Pf Lv Gam    a3b7d50449d9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvGam.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvGam.lean#L32-L37

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_ad.hex_bf.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvGam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}

theorem P2M_Formalism_MainNotions_N_Ln03_Pf_Pf_LvGam____a3b7d50449d9 (uZ : ℤ_[PD.p]ˣ) (ιZ : ℤ_[PD.p] →+* O) (s : ℕ) (j : DeltaT PD.p) (x : KsW W s) :
    (levW W uZ ιZ s).σ ((levW W uZ ιZ s).τ j x) = (levW W uZ ιZ s).τ j ((levW W uZ ιZ s).σ x) := by sorry

alias «Formalism».«MainNotions».«N».«Ln03».«Pf».«Pf_LvGam_στ» := P2M_Formalism_MainNotions_N_Ln03_Pf_Pf_LvGam____a3b7d50449d9
