-- Prove2me | Theorems.hex_c2.hex_72.Thm_P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_gam_sep__fe1b58f45d68
-- name    : P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_gam_sep__fe1b58f45d68
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:56:50.71043+00:00
-- url     : https://prove2.me/theorems/c2724fc1-8c40-521d-a116-e1f507ca01c9
-- title:
--   P2 M Formalism L2 SG Local Count Modules Loc Cnt Common gam sep  fe1b58f45d68: P2 M Formalism L2 SG Local Count Modules Loc Cnt Common gam sep  fe1b58f45d68
-- statement:
--   The P2 M Formalism L2 SG Local Count Modules Loc Cnt Common gam sep  fe1b58f45d68 construction uses the P2 M Formalism L2 SG Local Count Modules Loc Cnt Common gam sep  fe1b58f45d68 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/MemSpanOfSharp.lean#L137-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/MemSpanOfSharp.lean#L137-L153

import Definitions.hex_d8.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_DlRSwapZero
import Definitions.hex_ba.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_MemSpanOfSharp
import Theorems.hex_ea.hex_bf.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_omP_mem
import Theorems.hex_c5.hex_e6.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_z_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.LocCntCommon
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}

theorem P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_gam_sep__fe1b58f45d68 {t₁ t₂ : Term V M r} (hg₁ : GoodL H t₁) (hg₂ : GoodL H t₂) (hT : t₂.T' = t₁.T')
    (φ' : H.Wb t₁.f' ≃ₗ[E] H.Wb t₂.f')
    (hz : φ' (H.mkW t₁.f' ⟨_, z_mem H t₁.f' t₁.T' hg₁.2.2.1⟩) =
      H.mkW t₂.f' ⟨_, z_mem H t₂.f' t₂.T' hg₂.2.2.1⟩)
    (ho : φ' (H.mkW t₁.f' ⟨_, omP_mem H t₁.f' t₁.f (unit_swap H t₁.f t₁.f' hg₁.2.2.2.1)⟩) =
      H.mkW t₂.f' ⟨_, omP_mem H t₂.f' t₂.f (unit_swap H t₂.f t₂.f' hg₂.2.2.2.1)⟩) :
    ∀ p ∈ Gam' H t₁, ∀ q ∈ Gam' H t₂, PcL' H hg₂ q.2 = PcL' H hg₁ p.2 → q.2 = φ' p.2 := by sorry

alias «Formalism».«L2».«SG».«LocalCountModules».«LocCntCommon».«gam_sep'» := P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_gam_sep__fe1b58f45d68
