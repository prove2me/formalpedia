-- Prove2me | Theorems.hex_83.hex_58.Thm_Besicovitch_gramCertificates_wLower_22
-- name    : Besicovitch.gramCertificates_wLower_22
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:08:05.021352+00:00
-- url     : https://prove2.me/theorems/8358d1b8-597c-5355-808e-7c1e8543f9ed
-- title:
--   Besicovitch: gram Certificates w Lower 22
-- statement:
--   The Besicovitch construction uses the gram Certificates w Lower 22 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L574-L575
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L574-L575

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wLower_22 :
    (gramCertificates 22).wLower = 4 / 5 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wLower_22
