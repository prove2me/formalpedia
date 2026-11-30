-- Prove2me | Theorems.hex_80.hex_2d.Thm_P2M_Formalism_MainNotions_BridgeLemma__gluing_mass_of_fibre_structure_db01154265b1
-- name    : P2M_Formalism_MainNotions_BridgeLemma__gluing_mass_of_fibre_structure_db01154265b1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:00:00.01357+00:00
-- url     : https://prove2.me/theorems/802d88d6-410b-5301-aca7-630995d168b7
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  gluing mass of fibre structure db01154265b1: P2 M Formalism Main Notions Bridge Lemma  gluing mass of fibre structure db01154265b1
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  gluing mass of fibre structure db01154265b1 construction uses the P2 M Formalism Main Notions Bridge Lemma  gluing mass of fibre structure db01154265b1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GluingMassOfFibreStructure.lean#L96-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GluingMassOfFibreStructure.lean#L96-L106

import Definitions.hex_5f.hex_2b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ForPrimeFlagLattice
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_f4.hex_a3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfFibreStructure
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical

theorem P2M_Formalism_MainNotions_BridgeLemma__gluing_mass_of_fibre_structure_db01154265b1 (D : D7) (u : D.what₂.Word) (hpos : IsPosDef (D.sp.X 0).hT)
    (hlat : ForPrimeFlagLattice D u fun F0 Λ => Submodule.IsLattice D.host.E (L0X D Λ (lf D F0)))
    (hR : FibresOrthLatticeOneGenus D u) : WordRowsGluing D u := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«gluing_mass_of_fibre_structure» := P2M_Formalism_MainNotions_BridgeLemma__gluing_mass_of_fibre_structure_db01154265b1
