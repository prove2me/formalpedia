-- Prove2me | Theorems.hex_80.hex_bf.Thm_GlobalTheory_EX_SpaceAt_base
-- name    : GlobalTheory.EX.SpaceAt.base
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:53:16.138809+00:00
-- url     : https://prove2.me/theorems/80bf25b9-382b-46aa-8520-97201eec4e58
-- title:
--   Space At: base
-- statement:
--   The Space At construction uses the base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/DisjointConductorPlacesExcludedSet.lean#L400-L409
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/DisjointConductorPlacesExcludedSet.lean#L400-L409

import Mathlib
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_65.hex_98.Def_Formalism_LocalToGlobal_HermitianColumns_SymAll
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_fb.hex_a8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GoodPairSystems
import Definitions.hex_41.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointConductorPlacesExcludedSet
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.EX.SpaceAt.base {X : DivX D} {EX : ErrX D} {lev : LevelData D} {nch : NChoice D} {th : ThetaX D} {C : CharFrame D}
    {Tp : TupTied D C nch} (h : SpaceAt X EX lev nch th C Tp) :
    (∀ (u : D.what₂.Word) (pb : 𝓞 D.host.E), (pb : D.host.E) = D.host.conj (EX.piT u : D.host.E) →
      (lev u).Lb ⊔ Ideal.span {pb} • Submodule.span (𝓞 D.host.E)
        (dualSet (D.sp.cm.sig : D.host.E →+* D.host.E) D.sp.gram0 (lev u).Lb) = D.sp.crdLat0 (D.sp.X 0).L0) ∧
    ∃ dt : Formalism.L2.Herm.unitaryOneFiniteAdeles D.sp.cm →* D.Dt, ∀ (u : D.what₂.Word) (c : (D.mem u).C.cls 0) (x : Formalism.L2.Herm.unitaryOneFiniteAdeles D.sp.cm),
      Formalism.L2.Herm.IsDetOf D.sp.cm x
        ((lev u).y c : GL (Fin D.R.k) (D.host.E ⊗[D.host.F] Formalism.L2.Herm.Af D.host.F)) → D.detCls u 0 c = dt x := by sorry
