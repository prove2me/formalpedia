-- Prove2me | Theorems.hex_ce.hex_71.Thm_Formalism_MainNotions_N_Ln03_Pf_lvBasis_cmp_e_letter
-- name    : Formalism.MainNotions.N.Ln03.Pf.lvBasis_cmp_e_letter
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:56:36.174183+00:00
-- url     : https://prove2.me/theorems/ce71cdf2-b1a7-4182-b7f5-7aa298476a29
-- title:
--   Pf: lv Basis cmp e letter
-- statement:
--   The Pf construction uses the lv Basis cmp e letter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvBasis.lean#L92-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvBasis.lean#L92-L98

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_02.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvBasisCmp
import Definitions.hex_33.hex_87.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvBasis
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
    {hR : Ring9 W}
variable {T : LocLat G Qp LL O} {C : Coord W (baseIdOf hR) T} {i : ZMod n} {r : ℕ} {e : Fin r → C.V}

theorem Formalism.MainNotions.N.Ln03.Pf.lvBasis_cmp_e_letter (hBasis : Module.Basis (Fin r) (PowerSeries O) ↥((latOf C).N i))
    (hBasis_e : ∀ k, (hBasis k : C.V) = e k) (k : Fin r) :
    W.cmp T ⟨C.t i (e k), lvBasis_e_mem hBasis hBasis_e k⟩ ∈ DcrisL PD T.ρ (W.emb i) := by sorry
