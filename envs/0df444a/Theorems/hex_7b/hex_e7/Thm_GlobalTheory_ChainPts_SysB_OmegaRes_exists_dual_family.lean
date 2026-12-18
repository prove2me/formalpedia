-- Prove2me | Theorems.hex_7b.hex_e7.Thm_GlobalTheory_ChainPts_SysB_OmegaRes_exists_dual_family
-- name    : GlobalTheory.ChainPts.SysB.OmegaRes.exists_dual_family
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T00:49:28.860194+00:00
-- url     : https://prove2.me/theorems/7be72527-72f5-59cc-aa2e-93a3ebcae002
-- title:
--   Omega Res: exists dual family
-- statement:
--   The Omega Res construction uses the exists dual family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDualFamily.lean#L26-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDualFamily.lean#L26-L83

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_81.hex_49.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SplitMapEqZeroOfMemAnn
import Definitions.hex_ca.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TanEvBaseChange
import Definitions.hex_74.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfIsGrpPullback
import Definitions.hex_a7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProjectiveCotangentGlobalSectionsGroupSche
import Definitions.hex_b9.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualFamily
import Theorems.hex_cd.hex_8f.Thm_GlobalTheory_HopfQuot_exists_dual_family
import Theorems.hex_ad.hex_1c.Thm_GlobalTheory_exists_dual_family
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.GroupBplus
open GlobalTheory.DeRham (spOver)
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB GlobalTheory.ChainPts.SysB.OmegaRes
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {A A' : Type} [CommRing A] [CommRing A']
open GlobalTheory.LieVB GlobalTheory.VB GlobalTheory.HTSheaf GlobalTheory.LocM GlobalTheory.LocM.TanPair

theorem GlobalTheory.ChainPts.SysB.OmegaRes.exists_dual_family (t : SAB H (Sp A)) {G' : Over (Sp A')} [GrpObj G'] (σ : A →+* A') {ψ : G'.left ⟶ t.G.left}
    (hψ : IsGrpPullback G' t.G (spMap σ) ψ) [QuasiSeparated G'.hom] :
    ∃ (m : ℕ) (v : Fin m → Pdiv.LieG t.G) (v' : Fin m → Pdiv.LieG G') (e : Fin m → Pdiv.omega G'),
      (∀ i, (v' i).1.left ≫ ψ = spMap (Formalism.L2.Pj.dualMap σ) ≫ (v i).1.left) ∧ ∀ d : Pdiv.omega G', d = ∑ i, d.1 (v' i) • e i := by sorry
