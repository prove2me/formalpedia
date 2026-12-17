-- Prove2me | Theorems.hex_7d.hex_a1.Thm_P2M_GlobalTheory_CechKS_ev_sum_smul__027ab3c8b4e6
-- name    : P2M_GlobalTheory_CechKS_ev_sum_smul__027ab3c8b4e6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:08:25.727075+00:00
-- url     : https://prove2.me/theorems/7da17d09-9b85-5565-894a-3fbf21a65830
-- title:
--   P2 M Global Theory Cech KS ev sum smul  027ab3c8b4e6: P2 M Global Theory Cech KS ev sum smul  027ab3c8b4e6
-- statement:
--   The P2 M Global Theory Cech KS ev sum smul  027ab3c8b4e6 construction uses the P2 M Global Theory Cech KS ev sum smul  027ab3c8b4e6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCechRepresentativeChernClassTangentValue.lean#L176-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCechRepresentativeChernClassTangentValue.lean#L176-L184

import Mathlib
import Definitions.hex_75.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMapCompDualMap
import Definitions.hex_e9.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoboundarySndTr
import Definitions.hex_d8.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFormAbelianVarietyTranslateValue
import Definitions.hex_d4.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogChernCocycleContractionInvariantFieldTrivialiStatement
import Definitions.hex_3f.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCechRepresentativeChernClassTangentValue
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CechKS
variable {K : Type} [Field K] {A : Over (Sp K)} [GrpObj A]
variable {I : Type} {U : I → A.left.Opens}

theorem P2M_GlobalTheory_CechKS_ev_sum_smul__027ab3c8b4e6 {J : Type} (t : Finset J) (r : J → K) (c : J → Z1 (O (dp0 K) (A.hom ≫ 𝟙 (Sp K))))
    {T T' : Thick (dp0 K) (A.hom ≫ 𝟙 (Sp K))} (φ : T ⟶ T') :
    ev (∑ k ∈ t, r k • c k) φ = ∑ k ∈ t, r k • ev (c k) φ := by sorry

alias «GlobalTheory».«CechKS».«ev_sum_smul'» := P2M_GlobalTheory_CechKS_ev_sum_smul__027ab3c8b4e6
