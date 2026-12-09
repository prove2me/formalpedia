-- Prove2me | Theorems.hex_4f.hex_a4.Thm_GlobalTheory_DeRham_IsKSValue_exists_of_isAbelianScheme
-- name    : GlobalTheory.DeRham.IsKSValue.exists_of_isAbelianScheme
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T17:48:36.509858+00:00
-- url     : https://prove2.me/theorems/4fa4a9b5-b61c-540b-96f8-568d0e94a575
-- title:
--   Is KSValue: exists of is Abelian Scheme
-- statement:
--   The Is KSValue construction uses the exists of is Abelian Scheme property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KodairaSpencerUniqueValueAbelianSchemeField.lean#L21-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KodairaSpencerUniqueValueAbelianSchemeField.lean#L21-L78

import Mathlib
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_25.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeOrdVpBaseChangeOfNeBot
import Definitions.hex_92.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerMatrixUnique
import Definitions.hex_f9.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerUniqueValueAbelianSchemeField
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory GlobalTheory.DeRham GlobalTheory.Cris
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DeRham
open GlobalTheory.Published GlobalTheory.Published.AbelianDeRham
set_option maxHeartbeats 1000000

theorem GlobalTheory.DeRham.IsKSValue.exists_of_isAbelianScheme (P : AbelianDeRham) {K : Type} [Field K] {A : Over (Sp K)} [GrpObj A]
    {A' : Over (Sp (DualNumber K))} [GrpObj A'] {i : A.left ⟶ A'.left}
    (h : IsGrpPullback A A' (epsRed K) i) {g : ℕ} (hA : Semi.IsAbelianScheme A')
    (hg : SmoothOfRelativeDimension g A'.hom) {f : HdR A} (hf : f ∈ Fil A) : ∃ v, IsKSValue h f v := by sorry
