-- Prove2me | Theorems.hex_ac.hex_0d.Thm_P2M_Formalism_MainNotions_BridgeLemma__mem_orthLattice_iff_mem_sub_99093b34127c
-- name    : P2M_Formalism_MainNotions_BridgeLemma__mem_orthLattice_iff_mem_sub_99093b34127c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:07:49.87439+00:00
-- url     : https://prove2.me/theorems/ac0db756-d00e-4961-a089-af85acd47a53
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  mem orth Lattice iff mem sub 99093b34127c: P2 M Formalism Main Notions Bridge Lemma  mem orth Lattice iff mem sub 99093b34127c
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  mem orth Lattice iff mem sub 99093b34127c construction uses the P2 M Formalism Main Notions Bridge Lemma  mem orth Lattice iff mem sub 99093b34127c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/OrthLatticeIsIntegralOfUnimodular.lean#L79-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/OrthLatticeIsIntegralOfUnimodular.lean#L79-L79

import Definitions.hex_5f.hex_2b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ForPrimeFlagLattice
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_10.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_OrthLatticeIsIntegralOfUnimodular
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
variable {D : D7} {T : D.host.E} (Λ : LatV D) (F : LFlag (hS D) D.R.rS T)

theorem P2M_Formalism_MainNotions_BridgeLemma__mem_orthLattice_iff_mem_sub_99093b34127c {x : (D.sp.X 0).V} : x ∈ L0X D Λ F ↔ D.sp.iXY 0 x ∈ L0sub Λ F := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«mem_orthLattice_iff_mem_sub» := P2M_Formalism_MainNotions_BridgeLemma__mem_orthLattice_iff_mem_sub_99093b34127c
