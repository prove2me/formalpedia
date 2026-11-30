-- Prove2me | Theorems.hex_7d.hex_97.Thm_P2M_Formalism_MainNotions_BridgeLemma__orthLattice_isIntegral_of_unimodular_cabfd9cadd00
-- name    : P2M_Formalism_MainNotions_BridgeLemma__orthLattice_isIntegral_of_unimodular_cabfd9cadd00
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T09:31:33.297894+00:00
-- url     : https://prove2.me/theorems/7d970025-b8bd-4e24-b40d-ce89e4accfb6
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  orth Lattice is Integral of unimodular cabfd9cadd00: P2 M Formalism Main Notions Bridge Lemma  orth Lattice is Integral of unimodular cabfd9cadd00
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  orth Lattice is Integral of unimodular cabfd9cadd00 construction uses the P2 M Formalism Main Notions Bridge Lemma  orth Lattice is Integral of unimodular cabfd9cadd00 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/OrthLatticeIsIntegralOfUnimodular.lean#L81-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/OrthLatticeIsIntegralOfUnimodular.lean#L81-L92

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

theorem P2M_Formalism_MainNotions_BridgeLemma__orthLattice_isIntegral_of_unimodular_cabfd9cadd00 (hu : Formalism.HermitianLatticesTheory.IsUnimodular (hS D).hT Λ) :
    Formalism.HermitianLatticesTheory.IsIntegralLat (D.sp.X 0).hT (L0X D Λ F) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«orthLattice_isIntegral_of_unimodular» := P2M_Formalism_MainNotions_BridgeLemma__orthLattice_isIntegral_of_unimodular_cabfd9cadd00
