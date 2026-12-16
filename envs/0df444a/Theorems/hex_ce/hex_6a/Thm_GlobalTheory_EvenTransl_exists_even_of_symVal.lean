-- Prove2me | Theorems.hex_ce.hex_6a.Thm_GlobalTheory_EvenTransl_exists_even_of_symVal
-- name    : GlobalTheory.EvenTransl.exists_even_of_symVal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:25:18.586849+00:00
-- url     : https://prove2.me/theorems/ce6a29da-0c45-5cce-a9d8-b1153707cce8
-- title:
--   Even Transl: exists even of sym Val
-- statement:
--   The Even Transl construction uses the exists even of sym Val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrderTwoTranslateEvenCubicalBundle.lean#L460-L478
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrderTwoTranslateEvenCubicalBundle.lean#L460-L478

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_ec.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitClosed
import Definitions.hex_26.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGenTransl
import Definitions.hex_e2.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueLevelIso
import Definitions.hex_a1.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SurjectiveCubeOfGeneric
import Definitions.hex_32.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEvenCubicalTrivialisationLiftNilpotent
import Definitions.hex_2d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubWeilOneLeft
import Definitions.hex_7b.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GenericFibreCardTorsionCubicalPairingPerfect
import Definitions.hex_6e.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueBiTriv
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_f6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubicalWeilPairingEqAbelianPartImage
import Definitions.hex_d8.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivOfIsLBSplitTorus
import Definitions.hex_77.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenCubTriv
import Definitions.hex_91.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueOfIsAdicColimit
import Definitions.hex_39.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrderTwoTranslateEvenCubicalBundle
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.EvenTransl
open GlobalTheory.IndefiniteRowSideFullHecke.AlgebraLevelSetting (FormalTorus Lv pr)
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G]
  {X : Type} [AddCommGroup X]
set_option hygiene false in
local notation "𝔪" => IsLocalRing.maximalIdeal R
variable [Module.Free ℤ X] [Module.Finite ℤ X] {i₀ : splitTorus (Lv 𝔪 0) X ⟶ thickObj R 𝔪 0 G} (F : FormalTorus 𝔪 i₀)
  {t : (Multiplicative X →* ℤˣ) →* (𝟙_ (Over (Sp R)) ⟶ G)}
  (ht : ∀ φ e, (thick R 𝔪 e ≫ (t φ).left : Lv 𝔪 e ⟶ _) = (sgnPt (𝟙_ (Over (Lv 𝔪 e))) φ ≫ F.i e).left ≫ pr 𝔪 e G)
include ht

theorem GlobalTheory.EvenTransl.exists_even_of_symVal [IsAdicComplete 𝔪 R] [CharZero R] {P : CP G} (hw : ∀ φ, SymVal P (t φ).left 1) :
    ∃ P₀ : CP (thickObj R 𝔪 0 G), IsLevelCP 𝔪 0 P₀ P ∧ ∃ σ : CubTriv P₀.c i₀, σ.Even := by sorry
