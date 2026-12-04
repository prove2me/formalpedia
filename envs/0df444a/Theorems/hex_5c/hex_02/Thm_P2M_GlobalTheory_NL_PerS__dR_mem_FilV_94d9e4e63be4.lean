-- Prove2me | Theorems.hex_5c.hex_02.Thm_P2M_GlobalTheory_NL_PerS__dR_mem_FilV_94d9e4e63be4
-- name    : P2M_GlobalTheory_NL_PerS__dR_mem_FilV_94d9e4e63be4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:17:29.222491+00:00
-- url     : https://prove2.me/theorems/5c020378-3eb3-5d29-9381-6fa65f0019d2
-- title:
--   P2 M Global Theory NL Per S  d R mem Fil V 94d9e4e63be4: P2 M Global Theory NL Per S  d R mem Fil V 94d9e4e63be4
-- statement:
--   The P2 M Global Theory NL Per S  d R mem Fil V 94d9e4e63be4 construction uses the P2 M Global Theory NL Per S  d R mem Fil V 94d9e4e63be4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachImageDeRhamPlusComponentLevel.lean#L237-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachImageDeRhamPlusComponentLevel.lean#L237-L248

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_b0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMulLeft
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_dc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfIsIntegral
import Definitions.hex_58.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeAlgebraMapOC
import Definitions.hex_26.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachImageDeRhamPlusComponentLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.PerS
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {Zl Ai : Type} [CommRing Zl] [CommRing Ai] [Algebra Zl O] [Algebra Zl Ai]
    {W : LocWach PD LL O v n} {RW : Type} [CommRing RW] [Algebra O RW]
    {inclR : (O ⊗[Zl] Ai) →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : O ⊗[Zl] Ai}
    {E : EtTie W (O ⊗[Zl] Ai) RW inclR φR gR πA} {ιdR : Ai →+* BdR} {p1 : Ai} {tS zS : BdR}

theorem P2M_GlobalTheory_NL_PerS__dR_mem_FilV_94d9e4e63be4 (Ct : CmpTie W E ιdR p1 tS zS) (T : LocLat G Qp LL O) (hA : ∀ w, ιdR w ∈ PD.Fil 0)
    (y : TW (O ⊗[Zl] Ai) T) : Ct.βdR T y ∈ FilV PD (LL := LL) (V := T.V) 0 := by sorry

alias «GlobalTheory».«NL».«PerS».«βdR_mem_FilV» := P2M_GlobalTheory_NL_PerS__dR_mem_FilV_94d9e4e63be4
