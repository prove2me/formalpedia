-- Prove2me | Theorems.hex_9e.hex_20.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleLineBaseProof_replace_zeta_7987ebda968f
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleLineBaseProof_replace_zeta_7987ebda968f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:35:26.674126+00:00
-- url     : https://prove2.me/theorems/9e201e7f-ba0d-5f2f-8f32-109e49bdcbfd
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Flag Bundle Line Base Proof replace zeta 7987ebda968f: P2 M Ground Theory Heights  Heights Numbers DVR Flag Bundle Line Base Proof replace zeta 7987ebda
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Flag Bundle Line Base Proof replace zeta 7987ebda968f construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Flag Bundle Line Base Proof replace zeta 7987ebda968f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PFlagBundleLineBase.lean#L69-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PFlagBundleLineBase.lean#L69-L105

import Mathlib
import Definitions.hex_e4.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagBundle
import Definitions.hex_d8.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagLineSection
import Definitions.hex_dc.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagLineDegree
import Definitions.hex_82.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PNumericalSegre
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_fe.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagBundleLineBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open GroundTheory.Heights₂.Heights.NumbersDVR.FlagBundleLineBaseProof

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleLineBaseProof_replace_zeta_7987ebda968f {K : Type} [Fintype K] [DecidableEq K] {ι' : Option K → Type}
    [∀ o, Fintype (ι' o)] (F : Type) [Field F] (P : Ideal (MRing ι' F)) (hP : _root_.GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiProjPrime P)
    (e : ℕ) (hd : FieldNumbers.relDim P = ((e : ℕ) : WithBot (WithTop ℤ))) (c : K → ℤ)
    (bf bg : Option K → ℕ) (f g : MRing ι' F) (hf : _root_.GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog f bf) (hg : _root_.GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog g bg)
    (hfP : f ∉ P) (hgP : g ∉ P) (hfg : (fun o => (bf o : ℤ) - bg o) = zetaDeg - liftDeg c)
    (hdiv : ratDiv P f g = 0) :
    ∀ (n : ℕ) (Y : List (K → ℤ)), n + Y.length = e →
      intNumL F P (List.replicate n zetaDeg ++ Y.map liftDeg) =
        intNumL F P ((List.replicate n c ++ Y).map liftDeg) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«FlagBundleLineBaseProof».«replace_zeta» := P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleLineBaseProof_replace_zeta_7987ebda968f
