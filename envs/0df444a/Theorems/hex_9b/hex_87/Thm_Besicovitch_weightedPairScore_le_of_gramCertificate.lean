-- Prove2me | Theorems.hex_9b.hex_87.Thm_Besicovitch_weightedPairScore_le_of_gramCertificate
-- name    : Besicovitch.weightedPairScore_le_of_gramCertificate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:55:56.925319+00:00
-- url     : https://prove2.me/theorems/9b871cd4-b4b9-5591-9d81-3324e3a48dae
-- title:
--   Besicovitch: weighted Pair Score le of gram Certificate
-- statement:
--   A valid certificate bounds the weighted pair score on its radius rectangle.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateCore.lean#L512-L576
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateCore.lean#L512-L576

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_ea.hex_93.Def_Besicovitch_SixPoint_WeightedReduction
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Besicovitch

theorem Besicovitch.weightedPairScore_le_of_gramCertificate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (certificate : GramCertificate) (hvalid : certificate.Valid)
    (e p₁ p₂ w₁ w₂ : E) (he : ‖e‖ = 1) (hp₁ : ‖p₁‖ ≤ 1)
    (hw₁ : ‖w₁‖ ≤ 1) (hpsep : barC ≤ ‖p₁ - p₂‖)
    (hwsep : barC ≤ ‖w₁ - w₂‖)
    (hpLower : (certificate.pLower : ℝ) ≤ ‖p₂‖)
    (hpUpper : ‖p₂‖ ≤ certificate.pUpper)
    (hwLower : (certificate.wLower : ℝ) ≤ ‖w₂‖)
    (hwUpper : ‖w₂‖ ≤ certificate.wUpper) :
    weightedPairScore e barC gramLambda gramMu p₁ p₂ w₁ w₂ ≤ -(1 / 2000) := by sorry
