-- Prove2me | Theorems.hex_bb.hex_11.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_intPol_prod__a316e0e2357c
-- name    : P2M_Formalism_MainNotions_ColumnSystems_Pf_intPol_prod__a316e0e2357c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T17:49:27.118659+00:00
-- url     : https://prove2.me/theorems/bb11647d-855b-5140-b770-b63800454884
-- title:
--   P2 M Formalism Main Notions Column Systems Pf int Pol prod  a316e0e2357c: P2 M Formalism Main Notions Column Systems Pf int Pol prod  a316e0e2357c
-- statement:
--   The P2 M Formalism Main Notions Column Systems Pf int Pol prod  a316e0e2357c construction uses the P2 M Formalism Main Notions Column Systems Pf int Pol prod  a316e0e2357c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/DensitySumsAndDomination.lean#L114-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/DensitySumsAndDomination.lean#L114-L123

import Definitions.hex_dc.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestSegCore
import Definitions.hex_b3.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RecursionWithDensities
import Definitions.hex_22.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_LatticeLeSpanPsiImage
import Definitions.hex_54.hex_10.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_DivDerZero
import Definitions.hex_ab.hex_22.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_DensitySumsAndDomination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {O : Type} [CommRing O] [IsDomain O] {s r : ℕ} [NeZero r]

theorem P2M_Formalism_MainNotions_ColumnSystems_Pf_intPol_prod__a316e0e2357c {σ κ : Type} (t : Finset κ) (f : κ → MvPolynomial σ (KK O)) (h : ∀ i ∈ t, f i ∈ IntPol O σ) :
    ∏ i ∈ t, f i ∈ IntPol O σ := by sorry

alias «Formalism».«MainNotions».«ColumnSystems».«Pf».«intPol_prod'» := P2M_Formalism_MainNotions_ColumnSystems_Pf_intPol_prod__a316e0e2357c
