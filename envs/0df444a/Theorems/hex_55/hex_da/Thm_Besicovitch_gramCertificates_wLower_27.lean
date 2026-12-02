-- Prove2me | Theorems.hex_55.hex_da.Thm_Besicovitch_gramCertificates_wLower_27
-- name    : Besicovitch.gramCertificates_wLower_27
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:08:54.401161+00:00
-- url     : https://prove2.me/theorems/55da9fd6-9aa0-5620-a1ec-ecea6c790e12
-- title:
--   Besicovitch: gram Certificates w Lower 27
-- statement:
--   The Besicovitch construction uses the gram Certificates w Lower 27 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L634-L635
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L634-L635

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wLower_27 :
    (gramCertificates 27).wLower = 3 / 5 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wLower_27
