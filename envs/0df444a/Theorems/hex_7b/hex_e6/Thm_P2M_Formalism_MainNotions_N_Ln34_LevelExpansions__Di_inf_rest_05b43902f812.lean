-- Prove2me | Theorems.hex_7b.hex_e6.Thm_P2M_Formalism_MainNotions_N_Ln34_LevelExpansions__Di_inf_rest_05b43902f812
-- name    : P2M_Formalism_MainNotions_N_Ln34_LevelExpansions__Di_inf_rest_05b43902f812
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:28:36.004001+00:00
-- url     : https://prove2.me/theorems/7be640de-4545-5eb4-ae1c-59586d86b013
-- title:
--   P2 M Formalism Main Notions N Ln34 Level Expansions  Di inf rest 05b43902f812: P2 M Formalism Main Notions N Ln34 Level Expansions  Di inf rest 05b43902f812
-- statement:
--   The P2 M Formalism Main Notions N Ln34 Level Expansions  Di inf rest 05b43902f812 construction uses the P2 M Formalism Main Notions N Ln34 Level Expansions  Di inf rest 05b43902f812 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PiNSOfPi.lean#L49-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PiNSOfPi.lean#L49-L101

import Definitions.hex_b2.hex_c0.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LevelValueSmul
import Definitions.hex_76.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DescentValuation
import Definitions.hex_d0.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ConstantCoeffQZeroEqP
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_c1.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PiNSOfPi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.LevelExpansions
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.DescentValuation TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_N_Ln34_LevelExpansions__Di_inf_rest_05b43902f812 (T : LocLat G Qp LL O) (c : ZMod n) (ζ : LL) (τ : K →ₐ[Qp] LL)
    (h41 : ∀ (x : ↥(W.N T)) (k : ℤ), W.levN T c ζ ((letE c : LetA O n) • x) k ∈
      Formalism.MainNotions.DeltaInvariantLattices.ιDi W T c ⊓ Formalism.MainNotions.DeltaInvariantLattices.FilC (PD := PD) T τ (-k))
    (h42 : ∀ (k : ℤ), ∀ w ∈ FildR PD T.ρ τ (-k), ∃ (x : ↥(W.N T)) (a : LL), a ≠ 0 ∧
      (∀ j < k, a • W.levN T c ζ ((letE c : LetA O n) • x) j ∈
        Formalism.MainNotions.DeltaInvariantLattices.FilC (PD := PD) T τ (-j + 1)) ∧
      a • W.levN T c ζ ((letE c : LetA O n) • x) k - w ∈ Formalism.MainNotions.DeltaInvariantLattices.FilC (PD := PD) T τ (-k + 1))
    [FiniteDimensional LL ↥(Formalism.MainNotions.DeltaInvariantLattices.ιDi W T c)] [FiniteDimensional LL ↥(DdRE PD T.ρ τ)]
    (hdim : finrank LL ↥(Formalism.MainNotions.DeltaInvariantLattices.ιDi W T c) ≤ finrank LL ↥(DdRE PD T.ρ τ)) :
    Formalism.MainNotions.DeltaInvariantLattices.ιDi W T c ⊓ rest (PD := PD) T τ = ⊥ := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«LevelExpansions».«ιDi_inf_rest» := P2M_Formalism_MainNotions_N_Ln34_LevelExpansions__Di_inf_rest_05b43902f812
