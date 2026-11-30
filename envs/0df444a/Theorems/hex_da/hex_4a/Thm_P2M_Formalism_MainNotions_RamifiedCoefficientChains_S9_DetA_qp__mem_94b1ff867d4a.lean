-- Prove2me | Theorems.hex_da.hex_4a.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_DetA_qp__mem_94b1ff867d4a
-- name    : P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_DetA_qp__mem_94b1ff867d4a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:12:33.879204+00:00
-- url     : https://prove2.me/theorems/da4a7fd6-cb41-5fa5-8c6f-ccb410ff0d45
-- title:
--   P2 M Formalism Main Notions Ramified Coefficient Chains S9 Det A qp  mem 94b1ff867d4a: P2 M Formalism Main Notions Ramified Coefficient Chains S9 Det A qp  mem 94b1ff867d4a
-- statement:
--   The P2 M Formalism Main Notions Ramified Coefficient Chains S9 Det A qp  mem 94b1ff867d4a construction uses the P2 M Formalism Main Notions Ramified Coefficient Chains S9 Det A qp  mem 94b1ff867d4a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpsInLetterOfEvenIndex.lean#L136-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpsInLetterOfEvenIndex.lean#L136-L156

import Mathlib
import Definitions.hex_11.hex_e1.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerUnitAndQFactor
import Definitions.hex_1e.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_GCoordProp
import Definitions.hex_29.hex_f8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsInLetterOfEvenIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.DetA
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.LD Formalism.MainNotions.RamifiedCoefficientChains.S9.DetD
  Formalism.MainNotions.RamifiedCoefficientChains.S9.ShB Formalism.MainNotions.RamifiedCoefficientChains.S9.DetS TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
    (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_DetA_qp__mem_94b1ff867d4a (hE : Formalism.MainNotions.RamifiedCoefficientChains.DcrisExactStrict PD LL) (hC : Formalism.MainNotions.RamifiedCoefficientChains.CrysSubQuot PD LL)
    (hQ : Formalism.MainNotions.RamifiedCoefficientChains.DdREqDcris PD LL) (h5 : Formalism.MainNotions.DeltaInvariantLattices.P5W W) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W)
    {d : ℕ} {T₁ T₂ : LocLat G Qp LL O} {F : LatHom T₁.L T₂.L}
    {b : ZMod n → ℕ} {S η m : ℕ} (hS : SetCS W d T₁ T₂ F b S η m) (i : ZMod n) (hie : (i.val + d) % 2 = 0)
    {r : ℕ} (e' : Fin r → W.DD T₂) (he' : Formalism.MainNotions.RamifiedCoefficientChains.Sh.IsBas W T₂ (i - 1) e') (k : Fin r) :
    Formalism.MainNotions.LiftingTheory.qp W ^ (b i + S) • W.φD T₂ (e' k) ∈ NDl W T₂ i := by sorry

alias «Formalism».«MainNotions».«RamifiedCoefficientChains».«S9».«DetA».«qpφ_mem» := P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_DetA_qp__mem_94b1ff867d4a
