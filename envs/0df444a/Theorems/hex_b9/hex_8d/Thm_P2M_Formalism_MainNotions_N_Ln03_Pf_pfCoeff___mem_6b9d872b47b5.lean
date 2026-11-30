-- Prove2me | Theorems.hex_b9.hex_8d.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_pfCoeff___mem_6b9d872b47b5
-- name    : P2M_Formalism_MainNotions_N_Ln03_Pf_pfCoeff___mem_6b9d872b47b5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:54:15.48177+00:00
-- url     : https://prove2.me/theorems/b98d9854-138f-4322-a192-c7e5613161fa
-- title:
--   P2 M Formalism Main Notions N Ln03 Pf pf Coeff   mem 6b9d872b47b5: P2 M Formalism Main Notions N Ln03 Pf pf Coeff   mem 6b9d872b47b5
-- statement:
--   The P2 M Formalism Main Notions N Ln03 Pf pf Coeff   mem 6b9d872b47b5 construction uses the P2 M Formalism Main Notions N Ln03 Pf pf Coeff   mem 6b9d872b47b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfCoeff.lean#L301-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfCoeff.lean#L301-L307

import Definitions.hex_37.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordStepsOf
import Definitions.hex_a5.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfCoeff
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}

theorem P2M_Formalism_MainNotions_N_Ln03_Pf_pfCoeff___mem_6b9d872b47b5 (i j : ZMod n) {ε : W.EE} (h : ε ∈ EEl W j) :
    pfCoeff_σ W i ε ∈ EEl W (Equiv.swap 0 i j) := by sorry

alias «Formalism».«MainNotions».«N».«Ln03».«Pf».«pfCoeff_σ_mem» := P2M_Formalism_MainNotions_N_Ln03_Pf_pfCoeff___mem_6b9d872b47b5
