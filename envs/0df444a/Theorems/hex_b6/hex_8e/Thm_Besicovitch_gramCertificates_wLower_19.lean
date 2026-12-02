-- Prove2me | Theorems.hex_b6.hex_8e.Thm_Besicovitch_gramCertificates_wLower_19
-- name    : Besicovitch.gramCertificates_wLower_19
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:07:46.154773+00:00
-- url     : https://prove2.me/theorems/b68e7286-1248-5a7e-bcaf-b966eed767f9
-- title:
--   Besicovitch: gram Certificates w Lower 19
-- statement:
--   The Besicovitch construction uses the gram Certificates w Lower 19 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L538-L539
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L538-L539

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wLower_19 :
    (gramCertificates 19).wLower = 4 / 5 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wLower_19
