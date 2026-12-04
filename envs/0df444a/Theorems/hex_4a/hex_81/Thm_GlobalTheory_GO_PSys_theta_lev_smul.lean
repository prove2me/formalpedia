-- Prove2me | Theorems.hex_4a.hex_81.Thm_GlobalTheory_GO_PSys_theta_lev_smul
-- name    : GlobalTheory.GO.PSys.theta_lev_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:36:02.927226+00:00
-- url     : https://prove2.me/theorems/4a81b3a2-4217-5e61-9202-39d34b4a2baa
-- title:
--   PSys: theta lev smul
-- statement:
--   The PSys construction uses the theta lev smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/GlobSpecOfExists.lean#L365-L370
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/GlobSpecOfExists.lean#L365-L370

import Mathlib
import Definitions.hex_b5.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_DataGChain
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GO
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
open GlobalTheory.GO.PSys
variable {X : Fields} {n : ℕ} {lam : X.Tau → DomWeight n} {S : GSD X.K} (Y : PSys X n p lam S)
variable {P : Places p O Kf} (T : PlTie X P) (hn : n = P.m + 1)

theorem GlobalTheory.GO.PSys.theta_lev_smul {c : ℤ}
    (x : Y.ChiLift T c) (V : ValTie T hn lam c) (φ : S.EqFun) (a : Y.Comp) (g : Y.Gam (Y.rep a)) (d : S.D) :
    V.θ (Y.eV (φ.1 (g.1 • d))) =
      (((Y.lev T hn x a).χ g : Oˣ) : O) • (Y.lev T hn x a).actX g (V.θ (Y.eV (φ.1 d))) := by sorry
