-- Prove2me | Theorems.hex_da.hex_08.Thm_P2M_GlobalTheory_FactorDepth_toE_vX_vp__F_2c1bb67bcf53
-- name    : P2M_GlobalTheory_FactorDepth_toE_vX_vp__F_2c1bb67bcf53
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:19:40.34017+00:00
-- url     : https://prove2.me/theorems/da083c23-efac-5f30-a686-71c260616850
-- title:
--   P2 M Global Theory Factor Depth to E v X vp  F 2c1bb67bcf53: P2 M Global Theory Factor Depth to E v X vp  F 2c1bb67bcf53
-- statement:
--   The P2 M Global Theory Factor Depth to E v X vp  F 2c1bb67bcf53 construction uses the P2 M Global Theory Factor Depth to E v X vp  F 2c1bb67bcf53 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NonemptyValExtOfOverLa.lean#L120-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NonemptyValExtOfOverLa.lean#L120-L124

import Mathlib
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_73.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FormalGroupLawLogarithm
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_e1.hex_73.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonemptyClosedValuedExtensionOfCDVR
import Definitions.hex_45.hex_14.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ChartLocalDepthLeOfValuedExtensionBound
import Definitions.hex_1e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProdDetMemHaO
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
import Definitions.hex_31.hex_45.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfB
import Definitions.hex_23.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_TowerOfAt
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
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
open GlobalTheory GlobalTheory.FactorDepth
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.LawLog
variable {T : CDVR} {p : ℕ} [Fact p.Prime] (X : ValExt T p)

theorem P2M_GlobalTheory_FactorDepth_toE_vX_vp__F_2c1bb67bcf53 {e : ℕ} (he : vV T.V (p : T.Fr) = e) (x : T.Fr) :
    toE (vX_vp X (X.ιF x)) = nval T.V e x := by sorry

alias «GlobalTheory».«FactorDepth».«toE_vX_vp_ιF» := P2M_GlobalTheory_FactorDepth_toE_vX_vp__F_2c1bb67bcf53
