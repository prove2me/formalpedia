-- Prove2me | Theorems.hex_bd.hex_a0.Thm_GlobalTheory_UPel_HT_Hecke_ProdGalois_grpSchemeSquareProductMap_comp_fst
-- name    : GlobalTheory.UPel.HT.Hecke.ProdGalois.grpSchemeSquareProductMap_comp_fst
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:40:15.574517+00:00
-- url     : https://prove2.me/theorems/bda06cba-54bb-5250-b306-0cfecd6ff4bd
-- title:
--   Prod Galois: grp Scheme Square Product Map comp fst
-- statement:
--   The Prod Galois construction uses the grp Scheme Square Product Map comp fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsGaloisCoverGrpSchemeSquareProductMap.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsGaloisCoverGrpSchemeSquareProductMap.lean#L30-L32

import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_b6.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGaloisCoverGrpSchemeSquareProductMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.Hecke.ProdGalois
variable {S : Scheme.{0}}

theorem GlobalTheory.UPel.HT.Hecke.ProdGalois.grpSchemeSquareProductMap_comp_fst {A A' : Over S} [GrpObj A] [IsCommMonObj A] [GrpObj A'] [IsCommMonObj A'] (ψ : A ⟶ A') :
    sq2 ψ ≫ (fst A' A').left = (fst A A).left ≫ ψ.left := by sorry
