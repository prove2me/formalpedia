-- Prove2me | Theorems.hex_bd.hex_3a.Thm_GlobalTheory_Mean4O_Setup_shimXAt_eq
-- name    : GlobalTheory.Mean4O.Setup.shimXAt_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:37:05.746786+00:00
-- url     : https://prove2.me/theorems/bd3a418c-d9b3-5665-81c5-7e92d9887aee
-- title:
--   Setup: shim XAt eq
-- statement:
--   The Setup construction uses the shim XAt eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsUniqueLiesUnder.lean#L192-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsUniqueLiesUnder.lean#L192-L203

import Mathlib
import Definitions.hex_ab.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAlgAtlasAtlasOf
import Definitions.hex_94.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GeometrySectionsEqRiemannRoch
import Definitions.hex_87.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NormDetAtConstOfPlacewise
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_45.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToShimXEqShimXOfPkg
import Definitions.hex_68.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreimageConnectedComponentMem
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_04.hex_d3.Thm_GlobalTheory_ShFam_FinalTheorems_glob
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc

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
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4O
open GlobalTheory.Mean4O.Setup
variable {D : D7} (O : Setup D)

theorem GlobalTheory.Mean4O.Setup.shimXAt_eq {A : Amb D} {F : SrcFam A} {L : CmList A}
    {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)} {ng : NgPkg} (k : Kits F L (cxSt D.what₂.LL) jC ng)
    {N j : ℕ} (hN : 2 ≤ N) (hj : j ≤ N) (κ : Lv A) (h : 1 ≤ j ∧ j < N) (loc : LocSt D N j ng)
    (glob : GlobSt fun p => (loc.loc p).Mdl) (adm : AdmSt D N j jC) (met : MetIn (k N j hN hj κ).Φ)
    (e : (k N j hN hj κ).pad = padAt _ loc glob adm (flatSt _ _ met.hm) (arIn _ _ met.hm)) :
    shimXAt (cutSt _) (resSt _) k N j hN hj κ h = (ofKit h (k N j hN hj κ) adm met).Y := by sorry
