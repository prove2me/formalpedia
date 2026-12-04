-- Prove2me | Theorems.hex_4d.hex_cc.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_lvBasis_cmp_mem___f1450da9ee16
-- name    : P2M_Formalism_MainNotions_N_Ln03_Pf_lvBasis_cmp_mem___f1450da9ee16
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:04:35.986189+00:00
-- url     : https://prove2.me/theorems/4dcc09d2-9550-5b1b-afa8-28e2bb40f868
-- title:
--   P2 M Formalism Main Notions N Ln03 Pf lv Basis cmp mem   f1450da9ee16: P2 M Formalism Main Notions N Ln03 Pf lv Basis cmp mem   f1450da9ee16
-- statement:
--   The P2 M Formalism Main Notions N Ln03 Pf lv Basis cmp mem   f1450da9ee16 construction uses the P2 M Formalism Main Notions N Ln03 Pf lv Basis cmp mem   f1450da9ee16 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvBasisCmp.lean#L143-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvBasisCmp.lean#L143-L206

import Definitions.hex_76.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEvalPsPi
import Definitions.hex_a2.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvBasisPhi
import Definitions.hex_02.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvBasisCmp
import Theorems.hex_a8.hex_a4.Thm_Formalism_ExponentWindows_E_Prim_QQ_map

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

theorem P2M_Formalism_MainNotions_N_Ln03_Pf_lvBasis_cmp_mem___f1450da9ee16 (h3 : ∀ (x : ↥(W.N T)) (k : ℕ) (hk : W.Q ^ k • W.φD T x ∈ W.N T),
      W.cmp T ⟨_, hk⟩ = ((PD.p : LL) ^ k) • φVB PD (LL := LL) (V := T.V) (W.cmp T x))
    (j : ZMod n) {y : W.DD T} (hy : y ∈ W.N T) (hyj : (letE j : LetA O n) • y = y) :
    W.cmp T ⟨y, hy⟩ ∈ (Dcris PD T.ρ).map (φVB PD (LL := LL) (V := T.V)) := by sorry

alias «Formalism».«MainNotions».«N».«Ln03».«Pf».«lvBasis_cmp_mem_φ» := P2M_Formalism_MainNotions_N_Ln03_Pf_lvBasis_cmp_mem___f1450da9ee16
