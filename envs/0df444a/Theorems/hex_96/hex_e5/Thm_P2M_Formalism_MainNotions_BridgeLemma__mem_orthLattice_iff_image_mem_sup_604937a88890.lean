-- Prove2me | Theorems.hex_96.hex_e5.Thm_P2M_Formalism_MainNotions_BridgeLemma__mem_orthLattice_iff_image_mem_sup_604937a88890
-- name    : P2M_Formalism_MainNotions_BridgeLemma__mem_orthLattice_iff_image_mem_sup_604937a88890
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:53:21.48463+00:00
-- url     : https://prove2.me/theorems/96e5c887-0ddc-50c4-9c5c-74cce4cc22a0
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  mem orth Lattice iff image mem sup 604937a88890: P2 M Formalism Main Notions Bridge Lemma  mem orth Lattice iff image mem sup 604937a88890
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  mem orth Lattice iff image mem sup 604937a88890 construction uses the P2 M Formalism Main Notions Bridge Lemma  mem orth Lattice iff image mem sup 604937a88890 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/MemSupIsotropicOfDualPairing.lean#L63-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/MemSupIsotropicOfDualPairing.lean#L63-L70

import Definitions.hex_10.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_OrthLatticeIsIntegralOfUnimodular
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_f9.hex_32.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_MemSupIsotropicOfDualPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
  (he : F0.e = D.sp.hypE) (hz : F0.z = D.zmOf u) (Λ : LatV D)
include he hz

theorem P2M_Formalism_MainNotions_BridgeLemma__mem_orthLattice_iff_image_mem_sup_604937a88890 {x : (D.sp.X 0).V} :
    x ∈ L0X D Λ (lf D F0) ↔ D.sp.iXY 0 x ∈ Λ ⊔ toO (hS D) (Xsp (lf D F0)) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«mem_orthLattice_iff_image_mem_sup» := P2M_Formalism_MainNotions_BridgeLemma__mem_orthLattice_iff_image_mem_sup_604937a88890
