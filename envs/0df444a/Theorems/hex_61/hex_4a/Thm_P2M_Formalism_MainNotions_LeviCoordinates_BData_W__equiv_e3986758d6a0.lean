-- Prove2me | Theorems.hex_61.hex_4a.Thm_P2M_Formalism_MainNotions_LeviCoordinates_BData_W__equiv_e3986758d6a0
-- name    : P2M_Formalism_MainNotions_LeviCoordinates_BData_W__equiv_e3986758d6a0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:04:09.387233+00:00
-- url     : https://prove2.me/theorems/614abd7a-6fba-59c2-87da-9bc5aec97247
-- title:
--   P2 M Formalism Main Notions Levi Coordinates BData W  equiv e3986758d6a0: P2 M Formalism Main Notions Levi Coordinates BData W  equiv e3986758d6a0
-- statement:
--   The P2 M Formalism Main Notions Levi Coordinates BData W  equiv e3986758d6a0 construction uses the P2 M Formalism Main Notions Levi Coordinates BData W  equiv e3986758d6a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/BesselExistenceUniformOfFacts.lean#L174-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/BesselExistenceUniformOfFacts.lean#L174-L180

import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_e1.hex_d7.Def_Formalism_FlagUnipotentLattices_ThirdHeightFromSecond
import Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
attribute [instance] BData.hN BData.hI BData.hC BData.vN BData.vI BData.vF
open Formalism.MainNotions.LeviCoordinates.BData
variable (X : BData)
variable {X}

theorem P2M_Formalism_MainNotions_LeviCoordinates_BData_W__equiv_e3986758d6a0 (hX : X.Hyp) {B : X.H → X.Vp} (hB : X.IsFun B) (hs : X.OrbitSmooth) :
    IsSPsiEquiv X.z X.ψ X.π (X.W' B) := by sorry

alias «Formalism».«MainNotions».«LeviCoordinates».«BData».«W'_equiv» := P2M_Formalism_MainNotions_LeviCoordinates_BData_W__equiv_e3986758d6a0
