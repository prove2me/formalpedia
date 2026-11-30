-- Prove2me | Theorems.hex_63.hex_df.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_kerChain_of_pchain
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.kerChain_of_pchain
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:37:02.107515+00:00
-- url     : https://prove2.me/theorems/63df9fd6-adec-5ff2-b3ea-a923cc691742
-- title:
--   S9: ker Chain of pchain
-- statement:
--   The S9 construction uses the ker Chain of pchain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeBoundsOfThreeParts.lean#L228-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeBoundsOfThreeParts.lean#L228-L237

import Mathlib
import Definitions.hex_86.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeFiniteCohomologyGeneratorBound
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.kerChain_of_pchain {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) {FF : Type}
    [AddCommGroup FF] [Module O FF] (g : FF →ₗ[O] ↥(latticeFiniteCocycles PD T₂.L)) (n m : ℕ) (c : ℝ) (e : ℕ)
    (Bs : Submodule O FF) (ng nl : ℕ) (hng : ng ≤ 4 * n) (hnl : nl ≤ 3 * n / 2)
    (h : PChain (lenOl PD (O := O)) m c ⊤ Bs ng nl)
    (hB : ∀ x ∈ Bs, ((PD.p : O) ^ e) • (g x : G → T₂.V) ∈ F.ImF PD) : KerChain PD F g n m c e := by sorry
