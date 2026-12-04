-- Prove2me | Theorems.hex_73.hex_4c.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_lvFil__pow_surj_99fd634bef77
-- name    : P2M_Formalism_MainNotions_N_Ln03_Pf_lvFil__pow_surj_99fd634bef77
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:04:46.115189+00:00
-- url     : https://prove2.me/theorems/734cf74d-506c-5b2d-84ac-723cf1d0a973
-- title:
--   P2 M Formalism Main Notions N Ln03 Pf lv Fil  pow surj 99fd634bef77: P2 M Formalism Main Notions N Ln03 Pf lv Fil  pow surj 99fd634bef77
-- statement:
--   The P2 M Formalism Main Notions N Ln03 Pf lv Fil  pow surj 99fd634bef77 construction uses the P2 M Formalism Main Notions N Ln03 Pf lv Fil  pow surj 99fd634bef77 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvFil.lean#L237-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvFil.lean#L237-L259

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_64.hex_58.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvFil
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct Formalism.MainNotions.N.Ln03
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
    {W : LocWach PD LL O v n} {T : LocLat G Qp LL O} {c : ZMod n}

theorem P2M_Formalism_MainNotions_N_Ln03_Pf_lvFil__pow_surj_99fd634bef77 (hfin : FiniteDimensional LL ↥(Dcris PD T.ρ)) (s : ℕ) (y : T.V ⊗[Qp] B)
    (hy : y ∈ DcrisL PD T.ρ (W.emb c)) :
    ∃ x ∈ DcrisL PD T.ρ (W.emb (c - s)), ((φVB PD (LL := LL) (V := T.V) : Module.End LL (T.V ⊗[Qp] B)) ^ s) x = y := by sorry

alias «Formalism».«MainNotions».«N».«Ln03».«Pf».«lvFil_φpow_surj» := P2M_Formalism_MainNotions_N_Ln03_Pf_lvFil__pow_surj_99fd634bef77
