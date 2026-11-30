-- Prove2me | Theorems.hex_a3.hex_51.Thm_Formalism_L2_Geo_thmBI3R_of
-- name    : Formalism.L2.Geo.thmBI3R_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:11:46.101146+00:00
-- url     : https://prove2.me/theorems/a351e289-51f1-5ccb-8826-ceb34fbf07d7
-- title:
--   Geo: thm BI3 R of
-- statement:
--   The Geo construction uses the thm BI3 R of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/PluckerHadamard/StThmB.lean#L108-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/PluckerHadamard/StThmB.lean#L108-L109

import Definitions.hex_a4.hex_54.Def_Formalism_LocalToGlobal_LatticeGeometry_ShimuraSheafOfIndefiniteSubspace
import Definitions.hex_90.hex_83.Def_Formalism_LocalToGlobal_LatticeGeometry_ExtPtHt
import Definitions.hex_13.hex_1c.Def_Formalism_LocalToGlobal_LatticeGeometry_ViewsC
import Definitions.hex_7e.hex_dc.Def_Formalism_SharpRestriction_Divisibility_HeightShare
import Definitions.hex_f7.hex_a6.Def_Formalism_SharpRestriction_Divisibility_ProductFirstParts
import Definitions.hex_0c.hex_2f.Def_Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_StThmB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions MvPolynomial Filter Topology
open Formalism Formalism.L2 Formalism.L2.Geo
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type}
  {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)} {ng : NgPkg} {w : Dat D Lev}
variable (U : ShimU D G jC ng w) (h : w.Indef) (lev : Finset ℕ) (hlev : ∀ p ∈ lev, p.Prime)

theorem Formalism.L2.Geo.thmBI3R_of (E : ExtThmB U) (h3 : ThmBI3 U h lev hlev E) : ThmBI3R U h lev hlev E := by sorry
