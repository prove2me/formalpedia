-- Prove2me | Theorems.hex_cf.hex_f5.Thm_Formalism_MainNotions_N_Ln03_Pf_lvBasis_letter_pre
-- name    : Formalism.MainNotions.N.Ln03.Pf.lvBasis_letter_pre
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:31:28.532141+00:00
-- url     : https://prove2.me/theorems/cff5c246-1091-5d75-8c6e-c7159e117257
-- title:
--   Pf: lv Basis letter pre
-- statement:
--   The Pf construction uses the lv Basis letter pre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvBasisCmp.lean#L208-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvBasisCmp.lean#L208-L222

import Definitions.hex_76.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEvalPsPi
import Definitions.hex_a2.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvBasisPhi
import Definitions.hex_02.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvBasisCmp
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
    {T : LocLat G Qp LL O}

theorem Formalism.MainNotions.N.Ln03.Pf.lvBasis_letter_pre (hspan : Submodule.span LL (Set.range (W.cmp T)) = Dcris PD T.ρ)
    (h3 : ∀ (x : ↥(W.N T)) (k : ℕ) (hk : W.Q ^ k • W.φD T x ∈ W.N T),
      W.cmp T ⟨_, hk⟩ = ((PD.p : LL) ^ k) • φVB PD (LL := LL) (V := T.V) (W.cmp T x))
    (j : ZMod n) {d : T.V ⊗[Qp] B} (hd : d ∈ DcrisL PD T.ρ (W.emb j)) :
    ∃ d' ∈ DcrisL PD T.ρ (W.emb (j - 1)), φVB PD (LL := LL) (V := T.V) d' = d := by sorry
